import LambekX86Proof.RuntimeDecode
import LambekBackend.Native.V5

/-! Scalar templates at x86-model granularity. The backend supplies instruction
boundaries. Operand interpretation and relocation are checked against the ELF. -/
namespace LambekX86Proof.Flat
open LambekBackend
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.Insn
open RuntimeWP (movR testR opI cmpI)

def reg (r : X86Reg) : Gpr := .ofNumber r.encoding

def width : IntWidth → Size
  | .u8 => .b8 | .u16 => .b16 | .u32 => .b32 | .u64 => .b64

def wide : IntWidth → Size16Up
  | .u64 => .b64 | .u32 => .b32 | _ => .b16

def cond : CondCode → Cond
  | .eq => .equal | .ne => .notEqual | .lt => .below | .ge => .aboveOrEqual
  | .gt => .above | .le => .belowOrEqual | .slt => .less | .sge => .greaterOrEqual
  | .sgt => .greater | .sle => .lessOrEqual | .sign => .negative | .noSign => .nonNegative
  | .overflow => .overflow | .noOverflow => .noOverflow

def scale : LambekBackend.X86.Scale → Scale
  | .one => .x1 | .two => .x2 | .four => .x4 | .eight => .x8

def memory (b : X86Reg) (idx : LambekBackend.X86.Index) (d : Bits 64) : Address :=
  ⟨if b == .rsp || b == .rbp then .ss else .ds,
    .regs (some (reg b)) (idx.map fun (x,k) => ⟨reg x,scale k⟩), d, .b64⟩

def ext (sign : Sign) (w : IntWidth) (r : Gpr) (m : Gpr ⊕ Address) : Instr :=
  let src : Size32Down := match w with | .u8 => .b8 | .u16 => .b16 | _ => .b32
  .move (.extend sign (match sign with | .unsigned => .b32 | .signed => .b64) r src
    (match m with | .inl x => .reg (.low x) | .inr a => .mem a))

def memOp (op : LambekBackend.X86.Op) (w : IntWidth) (r : Gpr) (a : Address) : Option Instr :=
  match op with
  | .lea => some (.move (.lea (wide w) r a))
  | .store => some (.move (.mov (width w) (.mem a (.reg (.low r)))))
  | .mov => some (.move (.mov (width w) (.reg (.low r) (.mem a))))
  | .zx => some (ext .unsigned w r (.inr a))
  | .sx => some (ext .signed w r (.inr a))
  | _ => none

def rr (op : LambekBackend.X86.Op) (w : IntWidth) (r b : Gpr) : Option Instr :=
  match op with
  | .mov => some (movR (width w) r b)
  | .zx => some (ext .unsigned w r (.inl b))
  | .sx => some (ext .signed w r (.inl b))
  | .add => some (User.alu .add (width w) r b)
  | .sub => some (User.alu .sub (width w) r b)
  | .band => some (User.alu .and (width w) r b)
  | .bor => some (User.alu .or (width w) r b)
  | .bxor => some (User.alu .xor (width w) r b)
  | .cmp => some (.arithmetic (.cmp (width w) (.reg (.low r) (.reg (.low b)))))
  | .test => some (testR (width w) b r)
  | .imul => some (.arithmetic (.imul (wide w) (.inPlace r) (.reg (.low b)) .set))
  | .bsr => some (.bitOps (.scan .high (wide w) r (.reg (.low b))))
  | .bsf => some (.bitOps (.scan .low (wide w) r (.reg (.low b))))
  | _ => none

def group (r : Gpr) : LambekBackend.X86.Group → Instr
  | .bnot => .arithmetic (.not .b64 (.inPlace (.reg (.low r))))
  | .neg => .arithmetic (.unary .neg .b64 (.inPlace (.reg (.low r))) .set)
  | .mul => .arithmetic (.mul .unsigned .b64 (.reg (.low r)) .set)
  | .imul => .arithmetic (.mul .signed .b64 (.reg (.low r)) .set)
  | .div => .arithmetic (.div .unsigned .b64 (.reg (.low r)) .set)
  | .idiv => .arithmetic (.div .signed .b64 (.reg (.low r)) .set)
  | .call => .branch (.callIndirect .tracked .b64 (.reg (.low r)))
  | .jmp => .branch (.jmpIndirect .tracked .b64 (.reg (.low r)))

def shift (op : ShiftImmOp) (w : IntWidth) (r : X86Reg) (c : ShiftCount) : Instr :=
  let k : ShiftOp := match op with
    | .shl => .shl | .shr => .shr | .sar => .sar | .rol => .rol | .ror => .ror
  .shift (.shift k (width w) (.inPlace (.reg (.low (reg r)))) c .set)

def atom : LambekBackend.X86.Atom → Option Instr
  | .rr op w r b => rr op w (reg r) (reg b)
  | .mem op w r b d idx => memOp op w (reg r) (memory b idx (.ofInt 64 d))
  | .movabs r v => some (.move (.mov .b64 (.reg (.low (reg r)) (.imm v.toBitVec))))
  | .stack false r => some (.stack (.push .b64 (.reg (.low (reg r)))))
  | .stack true r => some (.stack (.pop .b64 (.reg (.low (reg r)))))
  | .imm .cmp r v => some (cmpI .b64 (reg r) (.ofInt 64 v))
  | .imm .add r v => some (opI .add .b64 (reg r) (.ofInt 64 v))
  | .imm .sub r v => some (opI .sub .b64 (reg r) (.ofInt 64 v))
  | .imm .band r v => some (opI .and .b64 (reg r) (.ofInt 64 v))
  | .group g r => some (group (reg r) g)
  | .shift op w r => some (shift op w r .cl)
  | .shiftImm op w r n => some (shift op w r (.imm n.toBitVec))
  | .bswap big r => some (.move (.bswap (if big then .b64 else .b32) (reg r)))
  | .setcc c r => some (.bitOps (.setcc (cond c) (.reg (.low (reg r)))))
  | .jne d => some (.branch (.jcc .notEqual .b64 (d.toBitVec.signExtend 64)))
  | .jmpShort d => some (.branch (.jmp .b64 (d.toBitVec.signExtend 64)))
  | .cqo => some (.move (.cwd .b64))
  | .ret => some RuntimeWP.ret.2
  | .trap => some (.move .ud2)
  | _ => none

/-- Scalar instructions that Lower keeps in the extended instruction family. -/
def extra : VecX86Instr → Option Instr
  | .loadMemSib w r b x k d _ =>
    let op := match w with | .u8 | .u16 => LambekBackend.X86.Op.zx | _ => .mov
    memOp op w (reg r) (memory b (some (x,k)) (d.toBitVec.signExtend 64))
  | .storeMemSib w b x k d r _ =>
    memOp .store w (reg r) (memory b (some (x,k)) (d.toBitVec.signExtend 64))
  | .xor32 r => some (RuntimeWP.clear (reg r))
  | .movImm32 r i => some (RuntimeWP.imm (reg r) i.toBitVec)
  | .imulImm64 r x i => some (.arithmetic
      (.imulImm .b64 (reg r) (.reg (.low (reg x))) (i.toBitVec.signExtend 64) .set))
  | .mul64NoPush x => some (group (reg x) .mul)
  | .aluImm64 op r i =>
    let k : _root_.X86.Insn.AluOp := match op with
      | .add => .add | .sub => .sub | .and => .and | .or => .or | .xor => .xor
    some (opI k .b64 (reg r) (i.toBitVec.signExtend 64))
  | .andImm32 r i => some (opI .and .b32 (reg r) i.toBitVec)
  | .shiftImm op w r i .. => some (shift op w r (.imm i.toBitVec))
  | .btImm r i _ => some (.bitOps (.bt .b64 (.reg (.low (reg r))) (.imm (.ofNat 64 i.toNat))))
  | .testImm32 r i => some (RuntimeWP.testI (reg r) i.toBitVec)
  | .cmov w c r x _ => some (.move (.cmovcc (cond c) (wide w) (.inPlace (reg r))
      (.reg (.low (reg x)))))
  | _ => none

end LambekX86Proof.Flat
