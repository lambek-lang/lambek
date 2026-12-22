# Multi-stage self-hosting build for Lambek v2:
#   1. Verifies & exports the Isabelle/HOL Hello World theory in Isabelle2026.
#   2. Builds Stage-0 host tools in parallel with Lean 4.36.0 (standalone,
#      without out-of-tree x86-model or the umbrella `lambek` CLI).
#   3. Extracts LambekOracles.SelfHost (lambekc.lirb) and verifies the
#      byte-identical self-hosting fixed point (default fast mode:
#      SELFHOST_OPT=0, SELFHOST_STAGES=1 -> stage0 == stage1; pass
#      --build-arg SELFHOST_OPT=1 --build-arg SELFHOST_STAGES=2 for the
#      full optimized 2-stage stage0 == stage1 == stage2 fixed point).
#   4. Compiles four freestanding zero-libc Hello World ELFs (always with
#      full --opt, flags=3) using the self-hosted lambekc:
#        - .lirt        (examples/hello/hello.lirt)
#        - Lean 4       (examples/hello/Hello.lean)
#        - Isabelle/HOL (examples/hello/isabelle/Hello.thy)
#        - Lambek .lbk  (examples/hello/hello.lbk)
#   5. Copies only the self-hosted compiler, the four standalone ELFs,
#      SHA256SUMS, and example sources into a minimal BusyBox runtime image.
#
# Fast build (default, from the repository root):
#   docker build -t lambek-selfhost .
# Full optimized 2-stage fixed point:
#   docker build --build-arg SELFHOST_OPT=1 --build-arg SELFHOST_STAGES=2 -t lambek-selfhost .
# Run:
#   docker run --rm lambek-selfhost

ARG DEBIAN_IMAGE=debian:bookworm-slim
ARG RUNTIME_IMAGE=busybox:1.37
ARG ISABELLE_VERSION=Isabelle2026
ARG ISABELLE_BASE_URL=https://isabelle.in.tum.de/website-Isabelle2026/dist
ARG SELFHOST_OPT=0
ARG SELFHOST_STAGES=1

# ---------------------------------------------------------------------------
# Stage 1: Isabelle2026 verification & Thingol export for Hello.thy
# ---------------------------------------------------------------------------
FROM ${DEBIAN_IMAGE} AS isabelle-export

ARG ISABELLE_VERSION
ARG ISABELLE_BASE_URL

RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl fontconfig fonts-dejavu-core perl zlib1g libstdc++6 libgcc-s1 \
    && rm -rf /var/lib/apt/lists/*

RUN set -eu; \
    arch="$(uname -m)"; \
    case "$arch" in \
      x86_64)  tarball="${ISABELLE_VERSION}_linux.tar.gz" ;; \
      aarch64) tarball="${ISABELLE_VERSION}_linux_arm.tar.gz" ;; \
      *) echo "Unsupported architecture: $arch" >&2; exit 1 ;; \
    esac; \
    mkdir -p /opt; \
    curl -fSL --retry 3 --retry-delay 5 "${ISABELLE_BASE_URL}/${tarball}" \
      | tar -xz -C /opt; \
    ln -s "/opt/${ISABELLE_VERSION}/bin/isabelle" /usr/local/bin/isabelle; \
    isabelle version

WORKDIR /src
COPY isabelle ./isabelle
COPY examples/hello/isabelle ./examples/hello/isabelle

RUN set -eu; \
    mkdir -p /out; \
    isabelle build -d isabelle -d examples/hello/isabelle LambekHello; \
    isabelle export -n -d isabelle -d examples/hello/isabelle \
      -O /out -p 2 -x "LambekHello.Hello:code/Hello.thingol" LambekHello; \
    test -s /out/Hello.thingol

# ---------------------------------------------------------------------------
# Stage 2: Lean 4.36.0 toolchain + Stage-0 build + Self-Host Fixed Point + ELFs
# ---------------------------------------------------------------------------
FROM ${DEBIAN_IMAGE} AS builder

RUN apt-get update && apt-get install -y --no-install-recommends \
      bash binutils ca-certificates curl git python3 xz-utils \
    && rm -rf /var/lib/apt/lists/*

ENV ELAN_HOME=/usr/local/elan
ENV PATH=/usr/local/elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin

COPY lean-toolchain /tmp/lean-toolchain
RUN set -eu; \
    toolchain="$(tr -d '\r\n' < /tmp/lean-toolchain)"; \
    curl -fSL --retry 3 --retry-delay 5 \
      https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain "$toolchain" --no-modify-path; \
    lean --version; \
    lake --version

WORKDIR /src
COPY lean-toolchain lakefile.toml lake-manifest.json ./
COPY lean ./lean
COPY runtime ./runtime
COPY examples ./examples

# Strip external x86-model requires inside the container so Lambek
# builds standalone without cloning x86-model in the Docker context.
COPY docker/prepare-standalone.py /tmp/prepare-standalone.py
RUN python3 /tmp/prepare-standalone.py

# Build Stage-0 host tools and the self-hosted compiler Lean source module
# in parallel (skipping the umbrella `lambek` CLI and `lambek_lang` PSTT/Kexp closure).
RUN lake --wfail build \
      LambekOracles.SelfHost \
      LambekStd.Io \
      LambekLang.Lower \
      lambek_extract \
      lambek_native

COPY --from=isabelle-export /out/Hello.thingol /out/ir/Hello.thingol
COPY docker/lir-tool.lean docker/selfhost-and-hello.sh ./docker/

# Self-host lambekc (default fast fixed point: SELFHOST_OPT=0, SELFHOST_STAGES=1)
# and compile all four Hello World ELFs (always --opt) with the self-hosted lambekc.
ARG SELFHOST_OPT
ARG SELFHOST_STAGES
RUN SELFHOST_OPT="${SELFHOST_OPT}" SELFHOST_STAGES="${SELFHOST_STAGES}" \
      bash docker/selfhost-and-hello.sh

# ---------------------------------------------------------------------------
# Stage 3: Minimal runtime image containing only the standalone zero-libc ELFs
# ---------------------------------------------------------------------------
FROM ${RUNTIME_IMAGE} AS runtime

WORKDIR /lambek
COPY --from=builder /out/bin /lambek/bin
COPY --from=builder /out/SHA256SUMS /lambek/SHA256SUMS
COPY --from=builder /out/examples/hello /lambek/examples/hello
COPY docker/run-hello.sh /lambek/run-hello.sh
RUN chmod 0755 /lambek/run-hello.sh

ENV PATH=/lambek/bin:/bin:/usr/bin
CMD ["/lambek/run-hello.sh"]
