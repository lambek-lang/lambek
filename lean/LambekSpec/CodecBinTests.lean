import LambekSpec.CodecBin

namespace LambekSpec.CodecBinTests
open CodecBin

def roundTrip (p : Prog) : Bool :=
  let bs := encodeProg p
  isLirb bs && decide (bs.data.toList = encodeProgList p) &&
    match decodeProg bs with
    | .error _ => false
    | .ok q => decide (q = p) && decide ((encodeProg q).data.toList = bs.data.toList)

private def empty : Prog := {
  schema := [], packs := [], sigs := [], statics := [], externs := [], funcs := [], main := 0
}

private def body (e : Expr) : Prog :=
  { empty with funcs := [{
      id := 0, paramVals := [], paramCaps := [], retVals := [], retCaps := [],
      body := e, numVals := 3, numCaps := 1, numPacks := 0
    }] }

private def vector : SimdShape := ⟨.v256, .u16⟩

#guard roundTrip (body (.step (.pure (.simd (.bin .uaddSat vector) [0]) [0, 1] 2)
  (.step (.pure (.simd (.narrow .v256 .u16 (some false))) [2, 1] 3) (.ret [3] [] {}))))
#guard roundTrip (body (.branch (.brHasFeat .vpclmul 0)
  [.step (.pure (.simd (.clmul .v512 17) [0]) [0, 1] 2) (.ret [2] [] {}), .trap 1]))
#guard roundTrip (body (.step (.pure (.const .u64 18446744073709551615) [] 0) (.exit 0 1)))

private def packs : PackTable := [(1, {
  poolArity := 1, disc := .nicheNull 0, slotCount := 1, isSend := false,
  arms := [{ valTypes := [] }, {
    existsQuant := { pools := [7] },
    valTypes := [.packSlot 1 [.param 0, .local 7] 2 0 true (.ro .static)],
    zeroValWits := [.eqPos (.var 3) (.offset 4 5)],
    hiddenCaps := [.poolCap (.local 7) (.share .half) (.ro true)]
  }]
})]

#guard roundTrip { empty with packs := packs }
#guard roundTrip { body (.step
    (.mem (.mkPack 1 [.static] 1 2 { pools := [(7, .var 3)] } (some 0) [1] (some 2) [3] [4] [5]))
    (.branch (.brOpenPack 1 [.static] 2 (some 0) [1] (some 2)
      [⟨{}, [], [], []⟩, ⟨{ pools := [7] }, [6], [7], [8]⟩])
      [.trap 9, .ret [6] [8] {}])) with packs := packs }

private def sig : FuncSig := {
  paramVals := [.bits (.vec vector)], paramCaps := [.feat .avx2],
  retVals := [.nz], retCaps := [.opaque 1 2
    ⟨none, [(3, ⟨5, -2, rfl⟩)], by decide, by decide⟩ true]
}

#guard roundTrip { empty with
  hasExtern := true, hasTau := true, hasRec := true,
  externs := [⟨1, .sysv, "λ中🌍\x00", sig, 256⟩],
  iface := some ⟨[("out", 0, .fast, sig)], [("in", 1, .bare, sig)], [], packs, [(2, sig)]⟩,
  statics := [⟨128, 8, .bits (.int .u8), [0, 128, 255], [.fnPtr 0 1, .staticPtr 8 2 3]⟩]
}

/-! Golden bytes and rejection at the program boundary. Mutations preserve
the rest of the stream, so accepting an alias would produce a full program. -/

private def rejected (bs : Bytes) : Bool :=
  match decodeProg ⟨bs.toArray⟩ with
  | .ok _ => false
  | .error _ => true

private def zeros : Bytes := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

#guard encodeProgList empty = [76, 73, 82, 66, 1] ++ zeros
#guard roundTrip empty
private def empty32 := {empty with wordWidth := .w32}
#guard encodeProgList empty32 = [76, 73, 82, 66, 0x81] ++ zeros
#guard isLirb (encodeProg empty32)
#guard roundTrip empty32
private def scalar := body (.step (.pure (.const .u32 42) [] 0) (.ret [0] [] {}))
#guard roundTrip {scalar with wordWidth := .w32}
#guard encodeProgList {scalar with wordWidth := .w32} =
  [76, 73, 82, 66, 0x81] ++ (encodeProgList scalar).drop 5
#guard isLirb ⟨header.toArray⟩
#guard !isLirb ⟨#[76, 73, 82, 66]⟩
#guard !isLirb ⟨#[76, 73, 82, 66, 2]⟩
#guard !isLirb ⟨#[76, 73, 82, 67, 1]⟩
#guard rejected ([77, 73, 82, 66, 1] ++ zeros)
#guard rejected ([76, 73, 82, 66, 2] ++ zeros)
#guard rejected ((encodeProgList empty).dropLast)
#guard rejected (encodeProgList empty ++ [0])
#guard rejected (header ++ [0x80, 0] ++ zeros.tail)
#guard rejected (header ++ [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0])
#guard rejected (header ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2])

-- First function's calling convention follows six counts and its id.
private def one := encodeProgList (body (.trap 0))
#guard rejected (one.take 12 ++ [3] ++ one.drop 13)

#guard putVarNat 127 [] = [127]
#guard putVarNat 128 [] = [128, 1]
#guard putVarNat 16384 [] = [128, 128, 1]
#guard getVarNat [0xff, 0x7f, 42] = some (16383, [42])
#guard getVarNat (putVarNat (2 ^ 137 + 3) [0, 1]) = some (2 ^ 137 + 3, [0, 1])
#guard getVarNat [0x80] = none
#guard getVarNat [0x80, 0] = none
#guard getVarNat [0x81, 0x80, 0] = none
#guard int.put (-1) [] = [1, 0]
#guard int.put 0 [] = [0, 0]
#guard string.put "λ" [] = [2, 0xce, 0xbb]
#guard uint64.get (putVarNat (2 ^ 64) []) = none
#guard bool.get [2] = none
#guard intWidth.get [4] = none
#guard string.get [2, 0xc0, 0x80] = none
#guard string.get [3, 0xed, 0xa0, 0x80] = none
#guard string.get [2, 0x41] = none
#guard dyadic.get [2, 1] = none
#guard dyadic.get [3, 1] = none
#guard share.get [0, 0] = none
-- Duplicate variable indices violate the strict ordering of a share.
#guard share.get [0, 2, 3, 1, 0, 0, 3, 1, 0, 0] = none

end LambekSpec.CodecBinTests
