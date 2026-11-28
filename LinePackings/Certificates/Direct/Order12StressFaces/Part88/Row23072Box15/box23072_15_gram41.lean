module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds

/-! # Gram checks for row 23072 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram40_left.bind (run row23072Orientation.signs 32 0x7385a16475327321b4906490213071203210a1877132a861b261406164902130712032107385a164705375328671406121303210738561b06490b96021307120321060527032b051325021505310))).map Grid.toRows)
private def box23072_15_gram41_run0 : Option (Grid 12) := box23072_15_gram41_run0Rows.map Grid.ofRows
private theorem box23072_15_gram41_run0_eq : (box23072_15_gram40_left.bind (run row23072Orientation.signs 32 0x7385a16475327321b4906490213071203210a1877132a861b261406164902130712032107385a164705375328671406121303210738561b06490b96021307120321060527032b051325021505310)) = box23072_15_gram41_run0 := by decide +kernel

private def box23072_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram41_run0.bind (run row23072Orientation.signs 7 0x7385a16475327321b49064902130))).map Grid.toRows)
private def box23072_15_gram41_run32 : Option (Grid 12) := box23072_15_gram41_run32Rows.map Grid.ofRows
private theorem box23072_15_gram41_run32_eq : (box23072_15_gram41_run0.bind (run row23072Orientation.signs 7 0x7385a16475327321b49064902130)) = box23072_15_gram41_run32 := by decide +kernel

private theorem box23072_15_gram41_run : box23072_15_gram40_left.bind (run row23072Orientation.signs 39 0x7385a16475327321b4906490213071203210a1877132a861b261406164902130712032107385a164705375328671406121303210738561b06490b96021307120321060527032b051325021505310) = box23072_15_gram41_run32 :=
  run_from_eq row23072Orientation.signs 32 7 0x7385a16475327321b4906490213071203210a1877132a861b261406164902130712032107385a164705375328671406121303210738561b06490b96021307120321060527032b051325021505310 box23072_15_gram41_run0_eq (box23072_15_gram41_run32_eq)

private def box23072_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram41_run32 0 0 1 11 (104660670382450) false).map Grid.toRows)
private def box23072_15_gram41_left : Option (Grid 12) := box23072_15_gram41_leftRows.map Grid.ofRows
private theorem box23072_15_gram41_left_eq : splitChild? row23072Orientation.signs box23072_15_gram41_run32 0 0 1 11 (104660670382450) false = box23072_15_gram41_left := by decide +kernel

private def box23072_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram41_run32 0 0 1 11 (104660670382450) true).map Grid.toRows)
private def box23072_15_gram41_right : Option (Grid 12) := box23072_15_gram41_rightRows.map Grid.ofRows
private theorem box23072_15_gram41_right_eq : splitChild? row23072Orientation.signs box23072_15_gram41_run32 0 0 1 11 (104660670382450) true = box23072_15_gram41_right := by decide +kernel

private def box23072_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram41_left.bind (run row23072Orientation.signs 8 0x40616490a164406161b061b5b761b051))).map Grid.toRows)
private def box23072_15_gram42_run0 : Option (Grid 12) := box23072_15_gram42_run0Rows.map Grid.ofRows
private theorem box23072_15_gram42_run0_eq : (box23072_15_gram41_left.bind (run row23072Orientation.signs 8 0x40616490a164406161b061b5b761b051)) = box23072_15_gram42_run0 := by decide +kernel

private theorem box23072_15_gram42_run : box23072_15_gram41_left.bind (run row23072Orientation.signs 8 0x40616490a164406161b061b5b761b051) = box23072_15_gram42_run0 :=
  box23072_15_gram42_run0_eq

private def box23072_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram42_run0 0 0 0 5 (172095489164438) false).map Grid.toRows)
private def box23072_15_gram42_left : Option (Grid 12) := box23072_15_gram42_leftRows.map Grid.ofRows
private theorem box23072_15_gram42_left_eq : splitChild? row23072Orientation.signs box23072_15_gram42_run0 0 0 0 5 (172095489164438) false = box23072_15_gram42_left := by decide +kernel

private def box23072_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram42_run0 0 0 0 5 (172095489164438) true).map Grid.toRows)
private def box23072_15_gram42_right : Option (Grid 12) := box23072_15_gram42_rightRows.map Grid.ofRows
private theorem box23072_15_gram42_right_eq : splitChild? row23072Orientation.signs box23072_15_gram42_run0 0 0 0 5 (172095489164438) true = box23072_15_gram42_right := by decide +kernel

private def box23072_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram42_left.bind (run row23072Orientation.signs 30 0x21a7a18771a4a164a1726152a2b1a2717461a2617621a6b0649021307120321074ba71baa187a0726052b7327132a2b1a0b1b351b251735021505310))).map Grid.toRows)
private def box23072_15_gram43_run0 : Option (Grid 12) := box23072_15_gram43_run0Rows.map Grid.ofRows
private theorem box23072_15_gram43_run0_eq : (box23072_15_gram42_left.bind (run row23072Orientation.signs 30 0x21a7a18771a4a164a1726152a2b1a2717461a2617621a6b0649021307120321074ba71baa187a0726052b7327132a2b1a0b1b351b251735021505310)) = box23072_15_gram43_run0 := by decide +kernel

private theorem box23072_15_gram43_run : box23072_15_gram42_left.bind (run row23072Orientation.signs 30 0x21a7a18771a4a164a1726152a2b1a2717461a2617621a6b0649021307120321074ba71baa187a0726052b7327132a2b1a0b1b351b251735021505310) = box23072_15_gram43_run0 :=
  box23072_15_gram43_run0_eq

def box23072_15_gram43 : Tree 12 := .close 30 0x21a7a18771a4a164a1726152a2b1a2717461a2617621a6b0649021307120321074ba71baa187a0726052b7327132a2b1a0b1b351b251735021505310
private theorem box23072_15_gram43_checked : box23072_15_gram43.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram43_run (by decide +kernel)

private def box23072_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram42_right.bind (run row23072Orientation.signs 32 0x764176216490712074ba60524061b72161b0b490b96021307120321071baa16465b26052b7814061b251b721a6b061b0649021307120321071baa187a087805365b26052b7327132a0b1b351b251b0517321215065105310))).map Grid.toRows)
private def box23072_15_gram44_run0 : Option (Grid 12) := box23072_15_gram44_run0Rows.map Grid.ofRows
private theorem box23072_15_gram44_run0_eq : (box23072_15_gram42_right.bind (run row23072Orientation.signs 32 0x764176216490712074ba60524061b72161b0b490b96021307120321071baa16465b26052b7814061b251b721a6b061b0649021307120321071baa187a087805365b26052b7327132a0b1b351b251b0517321215065105310)) = box23072_15_gram44_run0 := by decide +kernel

private def box23072_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram44_run0.bind (run row23072Orientation.signs 12 0x764176216490712074ba60524061b72161b0b490b9602130))).map Grid.toRows)
private def box23072_15_gram44_run32 : Option (Grid 12) := box23072_15_gram44_run32Rows.map Grid.ofRows
private theorem box23072_15_gram44_run32_eq : (box23072_15_gram44_run0.bind (run row23072Orientation.signs 12 0x764176216490712074ba60524061b72161b0b490b9602130)) = box23072_15_gram44_run32 := by decide +kernel

private theorem box23072_15_gram44_run : box23072_15_gram42_right.bind (run row23072Orientation.signs 44 0x764176216490712074ba60524061b72161b0b490b96021307120321071baa16465b26052b7814061b251b721a6b061b0649021307120321071baa187a087805365b26052b7327132a0b1b351b251b0517321215065105310) = box23072_15_gram44_run32 :=
  run_from_eq row23072Orientation.signs 32 12 0x764176216490712074ba60524061b72161b0b490b96021307120321071baa16465b26052b7814061b251b721a6b061b0649021307120321071baa187a087805365b26052b7327132a0b1b351b251b0517321215065105310 box23072_15_gram44_run0_eq (box23072_15_gram44_run32_eq)

def box23072_15_gram44 : Tree 12 := .close 44 0x764176216490712074ba60524061b72161b0b490b96021307120321071baa16465b26052b7814061b251b721a6b061b0649021307120321071baa187a087805365b26052b7327132a0b1b351b251b0517321215065105310
private theorem box23072_15_gram44_checked : box23072_15_gram44.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram44_run (by decide +kernel)

def box23072_15_gram42 : Tree 12 := .split 8 0x40616490a164406161b061b5b761b051 0 5 (172095489164438) box23072_15_gram43 box23072_15_gram44
private theorem box23072_15_gram42_checked : box23072_15_gram42.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram42_run box23072_15_gram42_left_eq box23072_15_gram42_right_eq box23072_15_gram43_checked box23072_15_gram44_checked

private def box23072_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram41_right.bind (run row23072Orientation.signs 32 0x7641649074ba40baa0726052a2b1a271a261b721b49071baa187b7a4a164716474614061b7217621a6b061b0b4906490b960b46074ba71baa187b7a4a164a06465b2a07260527461b261a2614061b721762161b0b4906490b960b46074ba71ba61b565b2b732a2b1b761b2614061b351b251b051b32161b0b210))).map Grid.toRows)
private def box23072_15_gram45_run0 : Option (Grid 12) := box23072_15_gram45_run0Rows.map Grid.ofRows
private theorem box23072_15_gram45_run0_eq : (box23072_15_gram41_right.bind (run row23072Orientation.signs 32 0x7641649074ba40baa0726052a2b1a271a261b721b49071baa187b7a4a164716474614061b7217621a6b061b0b4906490b960b46074ba71baa187b7a4a164a06465b2a07260527461b261a2614061b721762161b0b4906490b960b46074ba71ba61b565b2b732a2b1b761b2614061b351b251b051b32161b0b210)) = box23072_15_gram45_run0 := by decide +kernel

private def box23072_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram45_run0.bind (run row23072Orientation.signs 29 0x7641649074ba40baa0726052a2b1a271a261b721b49071baa187b7a4a164716474614061b7217621a6b061b0b4906490b960b46074ba71baa187))).map Grid.toRows)
private def box23072_15_gram45_run32 : Option (Grid 12) := box23072_15_gram45_run32Rows.map Grid.ofRows
private theorem box23072_15_gram45_run32_eq : (box23072_15_gram45_run0.bind (run row23072Orientation.signs 29 0x7641649074ba40baa0726052a2b1a271a261b721b49071baa187b7a4a164716474614061b7217621a6b061b0b4906490b960b46074ba71baa187)) = box23072_15_gram45_run32 := by decide +kernel

private theorem box23072_15_gram45_run : box23072_15_gram41_right.bind (run row23072Orientation.signs 61 0x7641649074ba40baa0726052a2b1a271a261b721b49071baa187b7a4a164716474614061b7217621a6b061b0b4906490b960b46074ba71baa187b7a4a164a06465b2a07260527461b261a2614061b721762161b0b4906490b960b46074ba71ba61b565b2b732a2b1b761b2614061b351b251b051b32161b0b210) = box23072_15_gram45_run32 :=
  run_from_eq row23072Orientation.signs 32 29 0x7641649074ba40baa0726052a2b1a271a261b721b49071baa187b7a4a164716474614061b7217621a6b061b0b4906490b960b46074ba71baa187b7a4a164a06465b2a07260527461b261a2614061b721762161b0b4906490b960b46074ba71ba61b565b2b732a2b1b761b2614061b351b251b051b32161b0b210 box23072_15_gram45_run0_eq (box23072_15_gram45_run32_eq)

def box23072_15_gram45 : Tree 12 := .close 61 0x7641649074ba40baa0726052a2b1a271a261b721b49071baa187b7a4a164716474614061b7217621a6b061b0b4906490b960b46074ba71baa187b7a4a164a06465b2a07260527461b261a2614061b721762161b0b4906490b960b46074ba71ba61b565b2b732a2b1b761b2614061b351b251b051b32161b0b210
private theorem box23072_15_gram45_checked : box23072_15_gram45.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram45_run (by decide +kernel)

def box23072_15_gram41 : Tree 12 := .split 39 0x7385a16475327321b4906490213071203210a1877132a861b261406164902130712032107385a164705375328671406121303210738561b06490b96021307120321060527032b051325021505310 1 11 (104660670382450) box23072_15_gram42 box23072_15_gram45
theorem box23072_15_gram41_checked : box23072_15_gram41.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram41_run box23072_15_gram41_left_eq box23072_15_gram41_right_eq box23072_15_gram42_checked box23072_15_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
