import LambekX86Proof.ValFlatTemplatesMem

namespace LambekX86Proof.Flat
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Mem

/-! Public template signatures, checked against Lean's elaborated types. -/

/--
info: LambekX86Proof.Flat.Mem.reloadCode {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {s : MSSACore} {c : NativeLower.Ctx} {r : X86Reg} {x : MVReg}
  {xs : NativeLower.Code} {y : U64} {loc : AllocLoc} (ready : ReadyHost e h Allocator.any launch W)
  (code : Code view base fp v) (rip : a.rip = pc view base i) (home : c.h[x]?.join = some loc)
  (source : HomeRel fp v a s c.fr (Bits.toNat (a.gpr.get Gpr.rsp)) y loc)
  (imm : ∀ (q : RematRecipe), loc = AllocLoc.remat q → immutableRemat q = true) (syms : Symbols view l f base s)
  (slots : Spills fp v a c.fr) (lower : NativeLower.reloadCode c x (NativeReg.x86Gpr r) = Except.ok xs)
  (win : Window view p l f i j xs)
  (k :
    ∀ (flags : X86.Flags),
      Block h.config fp W goal Q
        (have __src := a.set (reg r) y;
        { gpr := __src.gpr, rip := pc view base j, flags := flags })
        v) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.reloadCode

/--
info: LambekX86Proof.Flat.Mem.reloads {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {s : MSSACore} {c : NativeLower.Ctx} {xs : NativeLower.Code}
  (ready : ReadyHost e h Allocator.any launch W) (code : Code view base fp v) (rip : a.rip = pc view base i)
  (syms : Symbols view l f base s) (slots : Spills fp v a c.fr) (inputs : Inputs fp v a s c c.ins)
  (nd : (List.map Prod.snd c.ins).Nodup) (lower : NativeLower.reloads c = Except.ok xs) (win : Window view p l f i j xs)
  (k : ∀ (t : IntRegs), t.rip = pc view base j → Mem.Loaded s c.ins a t → Block h.config fp W goal Q t v) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.reloads

/--
info: LambekX86Proof.Flat.Mem.saveCode {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {s : MSSACore} {c : NativeLower.Ctx} {r : X86Reg} {x : MVReg}
  {xs : NativeLower.Code} {y : U64} {loc : AllocLoc} (ready : ReadyHost e h Allocator.any launch W)
  (code : Code view base fp v) (rip : a.rip = pc view base i) (home : c.h[x]?.join = some loc)
  (scalar :
    (∃ b, loc = AllocLoc.reg (NativeReg.x86Gpr b)) ∨
      (∃ l w, loc = AllocLoc.spill l RegBank.gpr w) ∨
        ∃ q, loc = AllocLoc.remat q ∧ Option.map UInt64.toBitVec (recipe s q) = some y)
  (val : a.gpr.get (reg r) = y) (slots : Spills fp v a c.fr) (apart : v.kernel.space.Apart)
  (lower : NativeLower.saveCode c x (NativeReg.x86Gpr r) = Except.ok xs) (win : Window view p l f i j xs)
  (k :
    ∀ (t : IntRegs) (z : V),
      WriteHome v a t z c.fr (Bits.toNat (a.gpr.get Gpr.rsp)) y loc →
        HomeRel fp z t s c.fr (Bits.toNat (a.gpr.get Gpr.rsp)) y loc →
          Block h.config fp W goal Q { gpr := t.gpr, rip := pc view base j, flags := t.flags } z) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.saveCode

/--
info: LambekX86Proof.Flat.Mem.shuffle {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j n : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {xs : NativeLower.Code} (ready : ReadyHost e h Allocator.any launch W)
  (code : Code view base fp v) (rip : a.rip = pc view base i) {ms : Mem.Moves} (scalar : Scalar ms)
  (nd : (List.map Prod.snd (edges ms)).Nodup) (fresh : ¬NativeReg.x86Gpr X86Reg.r11 ∈ List.map Prod.snd (edges ms))
  (lower : NativeLower.shuffle ArchId.x86_64 n ms = Except.ok xs) (win : Window view p l f i j xs)
  (k :
    ∀ (t : IntRegs),
      t.rip = pc view base j →
        (∀ (m : NativeReg × NativeReg), m ∈ edges ms → gprValue t m.snd = gprValue a m.fst) →
          (∀ (r : X86Reg),
              r ≠ X86Reg.r11 →
                ¬NativeReg.x86Gpr r ∈ List.map Prod.snd (edges ms) → t.gpr.get (reg r) = a.gpr.get (reg r)) →
            Block h.config fp W goal Q t v) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.shuffle

/--
info: LambekX86Proof.Flat.Mem.memCopy {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j n : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {xs : NativeLower.Code} {src dst : NativeLower.Base} {m : Nat} {y : U64}
  {old : List Byte} (ready : ReadyHost e h Allocator.any launch W) (code : Code view base fp v)
  (rip : a.rip = pc view base i) (lower : NativeLower.memCopy ArchId.x86_64 src m dst n 8 = Except.ok xs)
  (win : Window view p l f i j xs) (legal : Legal IntWidth.u64 (slotAddr a src m))
  (held : PointsTo v.kernel.space fp v.mem AccessKind.read (Bits.toNat (slotAddr a src m)) (Bits.toBytes y))
  (safe : reg (baseReg dst) ≠ Gpr.r11) (slot : Slot fp v (slotAddr a dst n) old) (apart : v.kernel.space.Apart)
  (k :
    PointsTo v.kernel.space fp (storeAt v (slotAddr a dst n) y).mem AccessKind.read (Bits.toNat (slotAddr a dst n))
        (Bits.toBytes y) →
      Block h.config fp W goal Q
        (have __src := a.set Gpr.r11 y;
        { gpr := __src.gpr, rip := pc view base j, flags := __src.flags })
        (storeAt v (slotAddr a dst n) y)) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.memCopy

/--
info: LambekX86Proof.Flat.Mem.toMem {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j n : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {c : NativeLower.Ctx} {xs : NativeLower.Code} {dst : NativeLower.Base}
  {x : Nat} {y : U64} {old : List Byte} {s : MSSACore} {loc : AllocLoc} (ready : ReadyHost e h Allocator.any launch W)
  (code : Code view base fp v) (rip : a.rip = pc view base i) (arch : c.arch = ArchId.x86_64)
  (home : c.h[x]?.join = some loc) (source : HomeRel fp v a s c.fr (Bits.toNat (a.gpr.get Gpr.rsp)) y loc)
  (imm : ∀ (q : RematRecipe), loc = AllocLoc.remat q → immutableRemat q = true) (syms : Symbols view l f base s)
  (slots : Spills fp v a c.fr) (lower : NativeLower.toMem c x dst n VClass.gpr = Except.ok xs)
  (win : Window view p l f i j xs) (safe : reg (baseReg dst) ≠ Gpr.r11) (slot : Slot fp v (slotAddr a dst n) old)
  (apart : v.kernel.space.Apart)
  (k :
    ∀ (t : IntRegs),
      t.rip = pc view base j →
        (∀ (r : Gpr), r ≠ Gpr.r11 → t.gpr.get r = a.gpr.get r) →
          PointsTo v.kernel.space fp (storeAt v (slotAddr a dst n) y).mem AccessKind.read
              (Bits.toNat (slotAddr a dst n)) (Bits.toBytes y) →
            Block h.config fp W goal Q t (storeAt v (slotAddr a dst n) y)) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.toMem

/--
info: LambekX86Proof.Flat.Mem.emitHome {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {sp x : U64} {size captures : Nat} {s d : Cell} {c : NativeLower.Ctx}
  {xs : NativeLower.Code} {fromHome toHome : NativeLower.HomeSlot} (ready : ReadyHost e h Allocator.any launch W)
  (ar : Arena view base fp sp size a v) (rip : a.rip = pc view base i) (arch : c.arch = ArchId.x86_64)
  (src : physical c.fr.stage captures fromHome = some s) (dst : physical c.fr.stage captures toHome = some d)
  (fs : Fits size s) (fd : Fits size d) (val : Contains fp sp a v x s)
  (lower : NativeLower.emitHome c captures (fromHome, toHome, VClass.gpr) = Except.ok xs)
  (win : Window view p l f i j xs)
  (k :
    ∀ (b : IntRegs) (y : V),
      b.rip = pc view base j →
        Arena view base fp sp size b y →
          Contains fp sp b y x d →
            (∀ (u : Cell) (z : U64), Fits size u → Clear s d u → Contains fp sp a v z u → Contains fp sp b y z u) →
              Block h.config fp W goal Q b y) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.emitHome

/--
info: LambekX86Proof.Flat.Mem.scheduleHomes {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {sp : U64} {size : Nat} {c : NativeLower.Ctx} {xs : NativeLower.Code}
  {ms : List NativeLower.HomeMove} {pre post : Places} {ρ : Values} (ready : ReadyHost e h Allocator.any launch W)
  (ar : Arena view base fp sp size a v) (rip : a.rip = pc view base i) (arch : c.arch = ArchId.x86_64)
  (route :
    Mem.Route size c.fr.stage (captureStart c ms)
      (Copies.schedule NativeLower.HomeSlot.temp (List.length (homePairs ms)) (homePairs ms))
      (NativeLower.scheduleHomes ms) pre post)
  (unique : (List.map Prod.snd (homePairs ms)).Nodup)
  (fresh : ¬NativeLower.HomeSlot.temp ∈ List.map Prod.snd (homePairs ms)) (initial : Represents fp sp a v ρ pre)
  (lower :
    NativeLower.concat (NativeLower.scheduleHomes ms) (NativeLower.emitHome c (captureStart c ms)) = Except.ok xs)
  (win : Window view p l f i j xs)
  (k :
    ∀ (b : IntRegs) (y : V) (σ : Values),
      b.rip = pc view base j →
        Arena view base fp sp size b y →
          Represents fp sp b y σ post →
            Copies.Correct NativeLower.HomeSlot.temp (homePairs ms) ρ σ → Block h.config fp W goal Q b y) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.scheduleHomes

/--
info: LambekX86Proof.Flat.Mem.sendEdge {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {c : NativeLower.Ctx} {xs : NativeLower.Code} {P : Post} {vs : List Nat}
  {slots : List CallSlot} {sp : U64} {size : Nat} (ready : ReadyHost e h Allocator.any launch W)
  (code : Code view base fp v) (apart : v.kernel.space.Apart) (rip : a.rip = pc view base i)
  (arch : c.arch = ArchId.x86_64) (win : Window view p l f i j xs)
  (k :
    ∀ (t : IntRegs) (y : V),
      Code view base fp y →
        y.kernel.space.Apart →
          P t y → Block h.config fp W goal Q { gpr := t.gpr, rip := pc view base j, flags := t.flags } y)
  (lower : NativeLower.sendEdge c vs slots = Except.ok xs) (pre : EdgeWP view l f base fp P c sp size a v vs slots) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.sendEdge

/--
info: LambekX86Proof.Flat.Mem.edgeMoves {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {c : NativeLower.Ctx} {xs : NativeLower.Code} {P : Post} {vs : List Nat}
  {ps : MPorts} {sp : U64} {size : Nat} (ready : ReadyHost e h Allocator.any launch W) (code : Code view base fp v)
  (apart : v.kernel.space.Apart) (rip : a.rip = pc view base i) (arch : c.arch = ArchId.x86_64)
  (win : Window view p l f i j xs)
  (k :
    ∀ (t : IntRegs) (y : V),
      Code view base fp y →
        y.kernel.space.Apart →
          P t y → Block h.config fp W goal Q { gpr := t.gpr, rip := pc view base j, flags := t.flags } y)
  (lower : NativeLower.edgeMoves c vs ps = Except.ok xs)
  (pre :
    ∀ (slots : List CallSlot), destinations c ps = Except.ok slots → EdgeWP view l f base fp P c sp size a v vs slots) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.edgeMoves

/--
info: LambekX86Proof.Flat.Mem.sendValues {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {c : NativeLower.Ctx} {xs : NativeLower.Code} {P : Post} {vs : List Nat}
  {slots : List CallSlot} {b : NativeLower.Base} (ready : ReadyHost e h Allocator.any launch W)
  (code : Code view base fp v) (apart : v.kernel.space.Apart) (rip : a.rip = pc view base i)
  (arch : c.arch = ArchId.x86_64) (win : Window view p l f i j xs)
  (k :
    ∀ (t : IntRegs) (y : V),
      Code view base fp y →
        y.kernel.space.Apart →
          P t y → Block h.config fp W goal Q { gpr := t.gpr, rip := pc view base j, flags := t.flags } y)
  (lower : NativeLower.sendValues c vs slots b = Except.ok xs)
  (pre : AbiWP view l f base fp P a v (sendPlan c vs slots b)) : Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.sendValues

/--
info: LambekX86Proof.Flat.Mem.sendOverlap {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {c : NativeLower.Ctx} {xs : NativeLower.Code} {P : Post} {vs : List Nat}
  {slots : List CallSlot} {sp : U64} {size : Nat} (ready : ReadyHost e h Allocator.any launch W)
  (code : Code view base fp v) (apart : v.kernel.space.Apart) (rip : a.rip = pc view base i)
  (arch : c.arch = ArchId.x86_64) (win : Window view p l f i j xs)
  (k :
    ∀ (t : IntRegs) (y : V),
      Code view base fp y →
        y.kernel.space.Apart →
          P t y → Block h.config fp W goal Q { gpr := t.gpr, rip := pc view base j, flags := t.flags } y)
  (lower : NativeLower.sendValues c vs slots NativeLower.Base.sp true = Except.ok xs)
  (pre : EdgeWP view l f base fp P c sp size a v vs slots) : Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.sendOverlap

/--
info: LambekX86Proof.Flat.Mem.receive {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {c : NativeLower.Ctx} {xs : NativeLower.Code} {P : Post} {vs : List Nat}
  {slots : List CallSlot} {b : NativeLower.Base} (ready : ReadyHost e h Allocator.any launch W)
  (code : Code view base fp v) (apart : v.kernel.space.Apart) (rip : a.rip = pc view base i)
  (arch : c.arch = ArchId.x86_64) (win : Window view p l f i j xs)
  (k :
    ∀ (t : IntRegs) (y : V),
      Code view base fp y →
        y.kernel.space.Apart →
          P t y → Block h.config fp W goal Q { gpr := t.gpr, rip := pc view base j, flags := t.flags } y)
  (lower : NativeLower.receive c vs slots b = Except.ok xs)
  (pre : AbiWP view l f base fp P a v (receivePlan c vs slots b)) : Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.receive

/--
info: LambekX86Proof.Flat.Mem.copyBlock {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {xs : NativeLower.Code} {P : Post}
  (ready : ReadyHost e h Allocator.any launch W) (code : Code view base fp v) (apart : v.kernel.space.Apart)
  (rip : a.rip = pc view base i) (win : Window view p l f i j xs) (wp : copyWP view l f base fp P xs a v)
  (k :
    ∀ (t : IntRegs) (y : V),
      Code view base fp y →
        y.kernel.space.Apart →
          P t y → Block h.config fp W goal Q { gpr := t.gpr, rip := pc view base j, flags := t.flags } y) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.copyBlock

/--
info: LambekX86Proof.Flat.Mem.stepParts {c : NativeLower.Ctx} {o t : NativeLower.Out} {pt : Point} {inst : MSSAInstr}
  (kind : Mem.Family inst) (used : Materialized (clean c) inst) (point : c.points[o.site - 1]? = some pt)
  (matchPt : (pt.site + 1 != o.site || pt.defs != inst.defs || pt.uses != inst.uses) = false)
  (lower : NativeLower.step c o inst = Except.ok t) :
  ∃ loads body stores,
    NativeLower.reloads (clean c) = Except.ok loads ∧
      NativeLower.simple (clean c) inst = Except.ok body ∧
        saves (clean c) = Except.ok stores ∧ t = o.emit (loads ++ body ++ stores)
-/
#guard_msgs in
#check Mem.stepParts

/--
info: LambekX86Proof.Flat.Mem.stepBlock {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {c : NativeLower.Ctx} {inst : MSSAInstr} {s : MSSACore} {P : Post}
  {loads body stores : NativeLower.Code} (ready : ReadyHost e h Allocator.any launch W) (code : Code view base fp v)
  (rip : a.rip = pc view base i) (syms : Symbols view l f base s) (slots : Spills fp v a c.fr)
  (inputs : Inputs fp v a s c c.ins) (nd : (List.map Prod.snd c.ins).Nodup)
  (pre : NativeLower.reloads c = Except.ok loads) (middle : NativeLower.simple c inst = Except.ok body)
  (post : saves c = Except.ok stores) (win : Window view p l f i j (loads ++ body ++ stores))
  (rule :
    ∀ (i' j' : Nat) (b : IntRegs),
      NativeLower.simple c inst = Except.ok body →
        Window view p l f i' j' body →
          b.rip = pc view base i' →
            Mem.Loaded s c.ins a b →
              (∀ (t : IntRegs) (y : V),
                  t.rip = pc view base j' →
                    Code view base fp y →
                      y.kernel.space.Apart → copyWP view l f base fp P stores t y → Block h.config fp W goal Q t y) →
                saves c = Except.ok stores → Window view p l f j' j stores → Block h.config fp W goal Q b v)
  (k :
    ∀ (t : IntRegs) (y : V),
      Code view base fp y →
        y.kernel.space.Apart →
          P t y → Block h.config fp W goal Q { gpr := t.gpr, rip := pc view base j, flags := t.flags } y) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.stepBlock

/--
info: LambekX86Proof.Flat.Mem.setupCall {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {c : NativeLower.Ctx} {xs : NativeLower.Code} {P : Post} {vs : List Nat}
  {abi : CallABI} {target : MCallTarget} {tail : Bool} (ready : ReadyHost e h Allocator.any launch W)
  (code : Code view base fp v) (apart : v.kernel.space.Apart) (rip : a.rip = pc view base i)
  (arch : c.arch = ArchId.x86_64) (win : Window view p l f i j xs)
  (k :
    ∀ (t : IntRegs) (y : V),
      Code view base fp y →
        y.kernel.space.Apart →
          P t y → Block h.config fp W goal Q { gpr := t.gpr, rip := pc view base j, flags := t.flags } y)
  (lower : NativeLower.setupCall c target vs abi tail = Except.ok xs)
  (pre : SetupWP view l f base fp P c target vs abi tail a v) : Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.setupCall

/--
info: LambekX86Proof.Flat.Mem.returns {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc} {base i j : Nat}
  {fp : Footprint} {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e : Evidence} {h : Host} {launch : Launch}
  {goal : TraceSpec interface} {Q : Post} {c : NativeLower.Ctx} {xs : NativeLower.Code} {P : Post} {vs : List Nat}
  {abi : CallABI} (ready : ReadyHost e h Allocator.any launch W) (code : Code view base fp v)
  (apart : v.kernel.space.Apart) (rip : a.rip = pc view base i) (arch : c.arch = ArchId.x86_64)
  (win : Window view p l f i j xs)
  (k :
    ∀ (t : IntRegs) (y : V),
      Code view base fp y →
        y.kernel.space.Apart →
          P t y → Block h.config fp W goal Q { gpr := t.gpr, rip := pc view base j, flags := t.flags } y)
  (lower : NativeLower.returns c vs abi = Except.ok xs) (pre : ReturnsWP view l f base fp P c vs abi xs a v) :
  Block h.config fp W goal Q a v
-/
#guard_msgs in
#check Mem.returns

end LambekX86Proof.Flat
