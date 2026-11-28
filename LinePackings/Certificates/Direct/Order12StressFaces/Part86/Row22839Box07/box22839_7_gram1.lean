module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box07.Bounds

/-! # Gram checks for row 22839 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram0_left.bind (run row22839Orientation.signs 15 0x502121303210215321303210215321303210215321303210954121303210))).map Grid.toRows)
private def box22839_7_gram1_run0 : Option (Grid 12) := box22839_7_gram1_run0Rows.map Grid.ofRows
private theorem box22839_7_gram1_run0_eq : (box22839_7_gram0_left.bind (run row22839Orientation.signs 15 0x502121303210215321303210215321303210215321303210954121303210)) = box22839_7_gram1_run0 := by decide +kernel

private theorem box22839_7_gram1_run : box22839_7_gram0_left.bind (run row22839Orientation.signs 15 0x502121303210215321303210215321303210215321303210954121303210) = box22839_7_gram1_run0 :=
  box22839_7_gram1_run0_eq

private def box22839_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram1_run0 0 0 4 5 (70838004121503) false).map Grid.toRows)
private def box22839_7_gram1_left : Option (Grid 12) := box22839_7_gram1_leftRows.map Grid.ofRows
private theorem box22839_7_gram1_left_eq : splitChild? row22839Orientation.signs box22839_7_gram1_run0 0 0 4 5 (70838004121503) false = box22839_7_gram1_left := by decide +kernel

private def box22839_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram1_run0 0 0 4 5 (70838004121503) true).map Grid.toRows)
private def box22839_7_gram1_right : Option (Grid 12) := box22839_7_gram1_rightRows.map Grid.ofRows
private theorem box22839_7_gram1_right_eq : splitChild? row22839Orientation.signs box22839_7_gram1_run0 0 0 4 5 (70838004121503) true = box22839_7_gram1_right := by decide +kernel

private def box22839_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram1_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_7_gram2_run0 : Option (Grid 12) := box22839_7_gram2_run0Rows.map Grid.ofRows
private theorem box22839_7_gram2_run0_eq : (box22839_7_gram1_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_7_gram2_run0 := by decide +kernel

private theorem box22839_7_gram2_run : box22839_7_gram1_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_7_gram2_run0 :=
  box22839_7_gram2_run0_eq

private def box22839_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram2_run0 0 0 0 5 (169009817297549) false).map Grid.toRows)
private def box22839_7_gram2_left : Option (Grid 12) := box22839_7_gram2_leftRows.map Grid.ofRows
private theorem box22839_7_gram2_left_eq : splitChild? row22839Orientation.signs box22839_7_gram2_run0 0 0 0 5 (169009817297549) false = box22839_7_gram2_left := by decide +kernel

private def box22839_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram2_run0 0 0 0 5 (169009817297549) true).map Grid.toRows)
private def box22839_7_gram2_right : Option (Grid 12) := box22839_7_gram2_rightRows.map Grid.ofRows
private theorem box22839_7_gram2_right_eq : splitChild? row22839Orientation.signs box22839_7_gram2_run0 0 0 0 5 (169009817297549) true = box22839_7_gram2_right := by decide +kernel

private def box22839_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram2_left.bind (run row22839Orientation.signs 4 0x5410406550646540))).map Grid.toRows)
private def box22839_7_gram3_run0 : Option (Grid 12) := box22839_7_gram3_run0Rows.map Grid.ofRows
private theorem box22839_7_gram3_run0_eq : (box22839_7_gram2_left.bind (run row22839Orientation.signs 4 0x5410406550646540)) = box22839_7_gram3_run0 := by decide +kernel

private theorem box22839_7_gram3_run : box22839_7_gram2_left.bind (run row22839Orientation.signs 4 0x5410406550646540) = box22839_7_gram3_run0 :=
  box22839_7_gram3_run0_eq

def box22839_7_gram3 : Tree 12 := .close 4 0x5410406550646540
private theorem box22839_7_gram3_checked : box22839_7_gram3.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram3_run (by decide +kernel)

private def box22839_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram2_right.bind (run row22839Orientation.signs 2 0x21535310))).map Grid.toRows)
private def box22839_7_gram4_run0 : Option (Grid 12) := box22839_7_gram4_run0Rows.map Grid.ofRows
private theorem box22839_7_gram4_run0_eq : (box22839_7_gram2_right.bind (run row22839Orientation.signs 2 0x21535310)) = box22839_7_gram4_run0 := by decide +kernel

private theorem box22839_7_gram4_run : box22839_7_gram2_right.bind (run row22839Orientation.signs 2 0x21535310) = box22839_7_gram4_run0 :=
  box22839_7_gram4_run0_eq

private def box22839_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram4_run0 0 0 4 5 (48187109742757) false).map Grid.toRows)
private def box22839_7_gram4_left : Option (Grid 12) := box22839_7_gram4_leftRows.map Grid.ofRows
private theorem box22839_7_gram4_left_eq : splitChild? row22839Orientation.signs box22839_7_gram4_run0 0 0 4 5 (48187109742757) false = box22839_7_gram4_left := by decide +kernel

private def box22839_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram4_run0 0 0 4 5 (48187109742757) true).map Grid.toRows)
private def box22839_7_gram4_right : Option (Grid 12) := box22839_7_gram4_rightRows.map Grid.ofRows
private theorem box22839_7_gram4_right_eq : splitChild? row22839Orientation.signs box22839_7_gram4_run0 0 0 4 5 (48187109742757) true = box22839_7_gram4_right := by decide +kernel

private def box22839_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_7_gram5_run0 : Option (Grid 12) := box22839_7_gram5_run0Rows.map Grid.ofRows
private theorem box22839_7_gram5_run0_eq : (box22839_7_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_7_gram5_run0 := by decide +kernel

private theorem box22839_7_gram5_run : box22839_7_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_7_gram5_run0 :=
  box22839_7_gram5_run0_eq

def box22839_7_gram5 : Tree 12 := .close 2 0xa7434351
private theorem box22839_7_gram5_checked : box22839_7_gram5.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram5_run (by decide +kernel)

private def box22839_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram4_right.bind (run row22839Orientation.signs 16 0x4031a69064904375a574a0547532a57473547532403143757354753273543210))).map Grid.toRows)
private def box22839_7_gram6_run0 : Option (Grid 12) := box22839_7_gram6_run0Rows.map Grid.ofRows
private theorem box22839_7_gram6_run0_eq : (box22839_7_gram4_right.bind (run row22839Orientation.signs 16 0x4031a69064904375a574a0547532a57473547532403143757354753273543210)) = box22839_7_gram6_run0 := by decide +kernel

private theorem box22839_7_gram6_run : box22839_7_gram4_right.bind (run row22839Orientation.signs 16 0x4031a69064904375a574a0547532a57473547532403143757354753273543210) = box22839_7_gram6_run0 :=
  box22839_7_gram6_run0_eq

private def box22839_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram6_run0 0 0 0 5 (187876593845762) false).map Grid.toRows)
private def box22839_7_gram6_left : Option (Grid 12) := box22839_7_gram6_leftRows.map Grid.ofRows
private theorem box22839_7_gram6_left_eq : splitChild? row22839Orientation.signs box22839_7_gram6_run0 0 0 0 5 (187876593845762) false = box22839_7_gram6_left := by decide +kernel

private def box22839_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram6_run0 0 0 0 5 (187876593845762) true).map Grid.toRows)
private def box22839_7_gram6_right : Option (Grid 12) := box22839_7_gram6_rightRows.map Grid.ofRows
private theorem box22839_7_gram6_right_eq : splitChild? row22839Orientation.signs box22839_7_gram6_run0 0 0 0 5 (187876593845762) true = box22839_7_gram6_right := by decide +kernel

private def box22839_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram6_left.bind (run row22839Orientation.signs 10 0x54baa5b6a6b5b465a57475327351325065405310))).map Grid.toRows)
private def box22839_7_gram7_run0 : Option (Grid 12) := box22839_7_gram7_run0Rows.map Grid.ofRows
private theorem box22839_7_gram7_run0_eq : (box22839_7_gram6_left.bind (run row22839Orientation.signs 10 0x54baa5b6a6b5b465a57475327351325065405310)) = box22839_7_gram7_run0 := by decide +kernel

private theorem box22839_7_gram7_run : box22839_7_gram6_left.bind (run row22839Orientation.signs 10 0x54baa5b6a6b5b465a57475327351325065405310) = box22839_7_gram7_run0 :=
  box22839_7_gram7_run0_eq

def box22839_7_gram7 : Tree 12 := .close 10 0x54baa5b6a6b5b465a57475327351325065405310
private theorem box22839_7_gram7_checked : box22839_7_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram7_run (by decide +kernel)

private def box22839_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram6_right.bind (run row22839Orientation.signs 26 0xa5b6a6b5a6546490a64065baa5b6a6b5a574a054605275324031a690649065403210a0542153a043605243514051215065405310))).map Grid.toRows)
private def box22839_7_gram8_run0 : Option (Grid 12) := box22839_7_gram8_run0Rows.map Grid.ofRows
private theorem box22839_7_gram8_run0_eq : (box22839_7_gram6_right.bind (run row22839Orientation.signs 26 0xa5b6a6b5a6546490a64065baa5b6a6b5a574a054605275324031a690649065403210a0542153a043605243514051215065405310)) = box22839_7_gram8_run0 := by decide +kernel

private theorem box22839_7_gram8_run : box22839_7_gram6_right.bind (run row22839Orientation.signs 26 0xa5b6a6b5a6546490a64065baa5b6a6b5a574a054605275324031a690649065403210a0542153a043605243514051215065405310) = box22839_7_gram8_run0 :=
  box22839_7_gram8_run0_eq

def box22839_7_gram8 : Tree 12 := .close 26 0xa5b6a6b5a6546490a64065baa5b6a6b5a574a054605275324031a690649065403210a0542153a043605243514051215065405310
private theorem box22839_7_gram8_checked : box22839_7_gram8.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram8_run (by decide +kernel)

def box22839_7_gram6 : Tree 12 := .split 16 0x4031a69064904375a574a0547532a57473547532403143757354753273543210 0 5 (187876593845762) box22839_7_gram7 box22839_7_gram8
private theorem box22839_7_gram6_checked : box22839_7_gram6.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram6_run box22839_7_gram6_left_eq box22839_7_gram6_right_eq box22839_7_gram7_checked box22839_7_gram8_checked

def box22839_7_gram4 : Tree 12 := .split 2 0x21535310 4 5 (48187109742757) box22839_7_gram5 box22839_7_gram6
private theorem box22839_7_gram4_checked : box22839_7_gram4.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram4_run box22839_7_gram4_left_eq box22839_7_gram4_right_eq box22839_7_gram5_checked box22839_7_gram6_checked

def box22839_7_gram2 : Tree 12 := .split 2 0xa7434351 0 5 (169009817297549) box22839_7_gram3 box22839_7_gram4
private theorem box22839_7_gram2_checked : box22839_7_gram2.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram2_run box22839_7_gram2_left_eq box22839_7_gram2_right_eq box22839_7_gram3_checked box22839_7_gram4_checked

private theorem box22839_7_gram9_run : box22839_7_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_7_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_7_gram1_right

private def box22839_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram1_right 0 0 0 5 (163941665322826) false).map Grid.toRows)
private def box22839_7_gram9_left : Option (Grid 12) := box22839_7_gram9_leftRows.map Grid.ofRows
private theorem box22839_7_gram9_left_eq : splitChild? row22839Orientation.signs box22839_7_gram1_right 0 0 0 5 (163941665322826) false = box22839_7_gram9_left := by decide +kernel

private def box22839_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram1_right 0 0 0 5 (163941665322826) true).map Grid.toRows)
private def box22839_7_gram9_right : Option (Grid 12) := box22839_7_gram9_rightRows.map Grid.ofRows
private theorem box22839_7_gram9_right_eq : splitChild? row22839Orientation.signs box22839_7_gram1_right 0 0 0 5 (163941665322826) true = box22839_7_gram9_right := by decide +kernel

private def box22839_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram9_left.bind (run row22839Orientation.signs 32 0x65baa587a5b6a6b5a674a574a743764275327351435185314231649042606540213053203210a587a74360527532435140515021649021502130532032106052502121506540))).map Grid.toRows)
private def box22839_7_gram10_run0 : Option (Grid 12) := box22839_7_gram10_run0Rows.map Grid.ofRows
private theorem box22839_7_gram10_run0_eq : (box22839_7_gram9_left.bind (run row22839Orientation.signs 32 0x65baa587a5b6a6b5a674a574a743764275327351435185314231649042606540213053203210a587a74360527532435140515021649021502130532032106052502121506540)) = box22839_7_gram10_run0 := by decide +kernel

private def box22839_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram10_run0.bind (run row22839Orientation.signs 3 0x65baa587a5b6))).map Grid.toRows)
private def box22839_7_gram10_run32 : Option (Grid 12) := box22839_7_gram10_run32Rows.map Grid.ofRows
private theorem box22839_7_gram10_run32_eq : (box22839_7_gram10_run0.bind (run row22839Orientation.signs 3 0x65baa587a5b6)) = box22839_7_gram10_run32 := by decide +kernel

private theorem box22839_7_gram10_run : box22839_7_gram9_left.bind (run row22839Orientation.signs 35 0x65baa587a5b6a6b5a674a574a743764275327351435185314231649042606540213053203210a587a74360527532435140515021649021502130532032106052502121506540) = box22839_7_gram10_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0x65baa587a5b6a6b5a674a574a743764275327351435185314231649042606540213053203210a587a74360527532435140515021649021502130532032106052502121506540 box22839_7_gram10_run0_eq (box22839_7_gram10_run32_eq)

def box22839_7_gram10 : Tree 12 := .close 35 0x65baa587a5b6a6b5a674a574a743764275327351435185314231649042606540213053203210a587a74360527532435140515021649021502130532032106052502121506540
private theorem box22839_7_gram10_checked : box22839_7_gram10.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram10_run (by decide +kernel)

private def box22839_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram9_right.bind (run row22839Orientation.signs 3 0xb39663526540))).map Grid.toRows)
private def box22839_7_gram11_run0 : Option (Grid 12) := box22839_7_gram11_run0Rows.map Grid.ofRows
private theorem box22839_7_gram11_run0_eq : (box22839_7_gram9_right.bind (run row22839Orientation.signs 3 0xb39663526540)) = box22839_7_gram11_run0 := by decide +kernel

private theorem box22839_7_gram11_run : box22839_7_gram9_right.bind (run row22839Orientation.signs 3 0xb39663526540) = box22839_7_gram11_run0 :=
  box22839_7_gram11_run0_eq

private def box22839_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram11_run0 0 0 4 5 (93488898500248) false).map Grid.toRows)
private def box22839_7_gram11_left : Option (Grid 12) := box22839_7_gram11_leftRows.map Grid.ofRows
private theorem box22839_7_gram11_left_eq : splitChild? row22839Orientation.signs box22839_7_gram11_run0 0 0 4 5 (93488898500248) false = box22839_7_gram11_left := by decide +kernel

private def box22839_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram11_run0 0 0 4 5 (93488898500248) true).map Grid.toRows)
private def box22839_7_gram11_right : Option (Grid 12) := box22839_7_gram11_rightRows.map Grid.ofRows
private theorem box22839_7_gram11_right_eq : splitChild? row22839Orientation.signs box22839_7_gram11_run0 0 0 4 5 (93488898500248) true = box22839_7_gram11_right := by decide +kernel

private def box22839_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram11_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_7_gram12_run0 : Option (Grid 12) := box22839_7_gram12_run0Rows.map Grid.ofRows
private theorem box22839_7_gram12_run0_eq : (box22839_7_gram11_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_7_gram12_run0 := by decide +kernel

private theorem box22839_7_gram12_run : box22839_7_gram11_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_7_gram12_run0 :=
  box22839_7_gram12_run0_eq

private def box22839_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram12_run0 0 0 0 5 (185342517858401) false).map Grid.toRows)
private def box22839_7_gram12_left : Option (Grid 12) := box22839_7_gram12_leftRows.map Grid.ofRows
private theorem box22839_7_gram12_left_eq : splitChild? row22839Orientation.signs box22839_7_gram12_run0 0 0 0 5 (185342517858401) false = box22839_7_gram12_left := by decide +kernel

private def box22839_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram12_run0 0 0 0 5 (185342517858401) true).map Grid.toRows)
private def box22839_7_gram12_right : Option (Grid 12) := box22839_7_gram12_rightRows.map Grid.ofRows
private theorem box22839_7_gram12_right_eq : splitChild? row22839Orientation.signs box22839_7_gram12_run0 0 0 0 5 (185342517858401) true = box22839_7_gram12_right := by decide +kernel

private def box22839_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram12_left.bind (run row22839Orientation.signs 18 0x54bab465a574654054bab465a5747532649065403210a743605273514351405121505310))).map Grid.toRows)
private def box22839_7_gram13_run0 : Option (Grid 12) := box22839_7_gram13_run0Rows.map Grid.ofRows
private theorem box22839_7_gram13_run0_eq : (box22839_7_gram12_left.bind (run row22839Orientation.signs 18 0x54bab465a574654054bab465a5747532649065403210a743605273514351405121505310)) = box22839_7_gram13_run0 := by decide +kernel

private theorem box22839_7_gram13_run : box22839_7_gram12_left.bind (run row22839Orientation.signs 18 0x54bab465a574654054bab465a5747532649065403210a743605273514351405121505310) = box22839_7_gram13_run0 :=
  box22839_7_gram13_run0_eq

def box22839_7_gram13 : Tree 12 := .close 18 0x54bab465a574654054bab465a5747532649065403210a743605273514351405121505310
private theorem box22839_7_gram13_checked : box22839_7_gram13.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram13_run (by decide +kernel)

private def box22839_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram12_right.bind (run row22839Orientation.signs 22 0x6490a574605275326540321021536052649065403210a57321536052649065403210a3542153405121505310))).map Grid.toRows)
private def box22839_7_gram14_run0 : Option (Grid 12) := box22839_7_gram14_run0Rows.map Grid.ofRows
private theorem box22839_7_gram14_run0_eq : (box22839_7_gram12_right.bind (run row22839Orientation.signs 22 0x6490a574605275326540321021536052649065403210a57321536052649065403210a3542153405121505310)) = box22839_7_gram14_run0 := by decide +kernel

private theorem box22839_7_gram14_run : box22839_7_gram12_right.bind (run row22839Orientation.signs 22 0x6490a574605275326540321021536052649065403210a57321536052649065403210a3542153405121505310) = box22839_7_gram14_run0 :=
  box22839_7_gram14_run0_eq

private def box22839_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram14_run0 0 0 4 5 (82163451310875) false).map Grid.toRows)
private def box22839_7_gram14_left : Option (Grid 12) := box22839_7_gram14_leftRows.map Grid.ofRows
private theorem box22839_7_gram14_left_eq : splitChild? row22839Orientation.signs box22839_7_gram14_run0 0 0 4 5 (82163451310875) false = box22839_7_gram14_left := by decide +kernel

private def box22839_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram14_run0 0 0 4 5 (82163451310875) true).map Grid.toRows)
private def box22839_7_gram14_right : Option (Grid 12) := box22839_7_gram14_rightRows.map Grid.ofRows
private theorem box22839_7_gram14_right_eq : splitChild? row22839Orientation.signs box22839_7_gram14_run0 0 0 4 5 (82163451310875) true = box22839_7_gram14_right := by decide +kernel

private def box22839_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram14_left.bind (run row22839Orientation.signs 7 0x54bab460b054b062b265a5746540))).map Grid.toRows)
private def box22839_7_gram15_run0 : Option (Grid 12) := box22839_7_gram15_run0Rows.map Grid.ofRows
private theorem box22839_7_gram15_run0_eq : (box22839_7_gram14_left.bind (run row22839Orientation.signs 7 0x54bab460b054b062b265a5746540)) = box22839_7_gram15_run0 := by decide +kernel

private theorem box22839_7_gram15_run : box22839_7_gram14_left.bind (run row22839Orientation.signs 7 0x54bab460b054b062b265a5746540) = box22839_7_gram15_run0 :=
  box22839_7_gram15_run0_eq

def box22839_7_gram15 : Tree 12 := .close 7 0x54bab460b054b062b265a5746540
private theorem box22839_7_gram15_checked : box22839_7_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram15_run (by decide +kernel)

private def box22839_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram14_right.bind (run row22839Orientation.signs 32 0xb4a5b465a564a65464906450654065baa5b6a6b56052a640654065baa5b6a6b5a05460526490a6406540a5b6a6b5a574a754a05460526490a6406540a574a054605240516540))).map Grid.toRows)
private def box22839_7_gram16_run0 : Option (Grid 12) := box22839_7_gram16_run0Rows.map Grid.ofRows
private theorem box22839_7_gram16_run0_eq : (box22839_7_gram14_right.bind (run row22839Orientation.signs 32 0xb4a5b465a564a65464906450654065baa5b6a6b56052a640654065baa5b6a6b5a05460526490a6406540a5b6a6b5a574a754a05460526490a6406540a574a054605240516540)) = box22839_7_gram16_run0 := by decide +kernel

private def box22839_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram16_run0.bind (run row22839Orientation.signs 3 0xb4a5b465a564))).map Grid.toRows)
private def box22839_7_gram16_run32 : Option (Grid 12) := box22839_7_gram16_run32Rows.map Grid.ofRows
private theorem box22839_7_gram16_run32_eq : (box22839_7_gram16_run0.bind (run row22839Orientation.signs 3 0xb4a5b465a564)) = box22839_7_gram16_run32 := by decide +kernel

private theorem box22839_7_gram16_run : box22839_7_gram14_right.bind (run row22839Orientation.signs 35 0xb4a5b465a564a65464906450654065baa5b6a6b56052a640654065baa5b6a6b5a05460526490a6406540a5b6a6b5a574a754a05460526490a6406540a574a054605240516540) = box22839_7_gram16_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0xb4a5b465a564a65464906450654065baa5b6a6b56052a640654065baa5b6a6b5a05460526490a6406540a5b6a6b5a574a754a05460526490a6406540a574a054605240516540 box22839_7_gram16_run0_eq (box22839_7_gram16_run32_eq)

def box22839_7_gram16 : Tree 12 := .close 35 0xb4a5b465a564a65464906450654065baa5b6a6b56052a640654065baa5b6a6b5a05460526490a6406540a5b6a6b5a574a754a05460526490a6406540a574a054605240516540
private theorem box22839_7_gram16_checked : box22839_7_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram16_run (by decide +kernel)

def box22839_7_gram14 : Tree 12 := .split 22 0x6490a574605275326540321021536052649065403210a57321536052649065403210a3542153405121505310 4 5 (82163451310875) box22839_7_gram15 box22839_7_gram16
private theorem box22839_7_gram14_checked : box22839_7_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram14_run box22839_7_gram14_left_eq box22839_7_gram14_right_eq box22839_7_gram15_checked box22839_7_gram16_checked

def box22839_7_gram12 : Tree 12 := .split 2 0xa7434351 0 5 (185342517858401) box22839_7_gram13 box22839_7_gram14
private theorem box22839_7_gram12_checked : box22839_7_gram12.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram12_run box22839_7_gram12_left_eq box22839_7_gram12_right_eq box22839_7_gram13_checked box22839_7_gram14_checked

private def box22839_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram11_right.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_7_gram17_run0 : Option (Grid 12) := box22839_7_gram17_run0Rows.map Grid.ofRows
private theorem box22839_7_gram17_run0_eq : (box22839_7_gram11_right.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_7_gram17_run0 := by decide +kernel

private theorem box22839_7_gram17_run : box22839_7_gram11_right.bind (run row22839Orientation.signs 2 0x64904051) = box22839_7_gram17_run0 :=
  box22839_7_gram17_run0_eq

private def box22839_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram17_run0 0 0 0 5 (185342517858401) false).map Grid.toRows)
private def box22839_7_gram17_left : Option (Grid 12) := box22839_7_gram17_leftRows.map Grid.ofRows
private theorem box22839_7_gram17_left_eq : splitChild? row22839Orientation.signs box22839_7_gram17_run0 0 0 0 5 (185342517858401) false = box22839_7_gram17_left := by decide +kernel

private def box22839_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram17_run0 0 0 0 5 (185342517858401) true).map Grid.toRows)
private def box22839_7_gram17_right : Option (Grid 12) := box22839_7_gram17_rightRows.map Grid.ofRows
private theorem box22839_7_gram17_right_eq : splitChild? row22839Orientation.signs box22839_7_gram17_run0 0 0 0 5 (185342517858401) true = box22839_7_gram17_right := by decide +kernel

private def box22839_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram17_left.bind (run row22839Orientation.signs 32 0xa78484bab854b46084bab854b05475326490b460321084bab854b05485712130321084bab8547154b460213084bab054b460b8958475b05460527532b960b4606540b054b4603210b9a6b062857164909540b2657154b054605275327351405185313250215065405310))).map Grid.toRows)
private def box22839_7_gram18_run0 : Option (Grid 12) := box22839_7_gram18_run0Rows.map Grid.ofRows
private theorem box22839_7_gram18_run0_eq : (box22839_7_gram17_left.bind (run row22839Orientation.signs 32 0xa78484bab854b46084bab854b05475326490b460321084bab854b05485712130321084bab8547154b460213084bab054b460b8958475b05460527532b960b4606540b054b4603210b9a6b062857164909540b2657154b054605275327351405185313250215065405310)) = box22839_7_gram18_run0 := by decide +kernel

private def box22839_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram18_run0.bind (run row22839Orientation.signs 21 0xa78484bab854b46084bab854b05475326490b460321084bab854b05485712130321084bab8547154b460))).map Grid.toRows)
private def box22839_7_gram18_run32 : Option (Grid 12) := box22839_7_gram18_run32Rows.map Grid.ofRows
private theorem box22839_7_gram18_run32_eq : (box22839_7_gram18_run0.bind (run row22839Orientation.signs 21 0xa78484bab854b46084bab854b05475326490b460321084bab854b05485712130321084bab8547154b460)) = box22839_7_gram18_run32 := by decide +kernel

private theorem box22839_7_gram18_run : box22839_7_gram17_left.bind (run row22839Orientation.signs 53 0xa78484bab854b46084bab854b05475326490b460321084bab854b05485712130321084bab8547154b460213084bab054b460b8958475b05460527532b960b4606540b054b4603210b9a6b062857164909540b2657154b054605275327351405185313250215065405310) = box22839_7_gram18_run32 :=
  run_from_eq row22839Orientation.signs 32 21 0xa78484bab854b46084bab854b05475326490b460321084bab854b05485712130321084bab8547154b460213084bab054b460b8958475b05460527532b960b4606540b054b4603210b9a6b062857164909540b2657154b054605275327351405185313250215065405310 box22839_7_gram18_run0_eq (box22839_7_gram18_run32_eq)

private def box22839_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram18_run32 0 0 4 5 (104814345689621) false).map Grid.toRows)
private def box22839_7_gram18_left : Option (Grid 12) := box22839_7_gram18_leftRows.map Grid.ofRows
private theorem box22839_7_gram18_left_eq : splitChild? row22839Orientation.signs box22839_7_gram18_run32 0 0 4 5 (104814345689621) false = box22839_7_gram18_left := by decide +kernel

private def box22839_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram18_run32 0 0 4 5 (104814345689621) true).map Grid.toRows)
private def box22839_7_gram18_right : Option (Grid 12) := box22839_7_gram18_rightRows.map Grid.ofRows
private theorem box22839_7_gram18_right_eq : splitChild? row22839Orientation.signs box22839_7_gram18_run32 0 0 4 5 (104814345689621) true = box22839_7_gram18_right := by decide +kernel

private def box22839_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram18_left.bind (run row22839Orientation.signs 2 0x54baa574))).map Grid.toRows)
private def box22839_7_gram19_run0 : Option (Grid 12) := box22839_7_gram19_run0Rows.map Grid.ofRows
private theorem box22839_7_gram19_run0_eq : (box22839_7_gram18_left.bind (run row22839Orientation.signs 2 0x54baa574)) = box22839_7_gram19_run0 := by decide +kernel

private theorem box22839_7_gram19_run : box22839_7_gram18_left.bind (run row22839Orientation.signs 2 0x54baa574) = box22839_7_gram19_run0 :=
  box22839_7_gram19_run0_eq

def box22839_7_gram19 : Tree 12 := .close 2 0x54baa574
private theorem box22839_7_gram19_checked : box22839_7_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram19_run (by decide +kernel)

private def box22839_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram18_right.bind (run row22839Orientation.signs 16 0x8574854184ba54bab8a4b85485718541b46084ba8475a574b8547154b0544051))).map Grid.toRows)
private def box22839_7_gram20_run0 : Option (Grid 12) := box22839_7_gram20_run0Rows.map Grid.ofRows
private theorem box22839_7_gram20_run0_eq : (box22839_7_gram18_right.bind (run row22839Orientation.signs 16 0x8574854184ba54bab8a4b85485718541b46084ba8475a574b8547154b0544051)) = box22839_7_gram20_run0 := by decide +kernel

private theorem box22839_7_gram20_run : box22839_7_gram18_right.bind (run row22839Orientation.signs 16 0x8574854184ba54bab8a4b85485718541b46084ba8475a574b8547154b0544051) = box22839_7_gram20_run0 :=
  box22839_7_gram20_run0_eq

def box22839_7_gram20 : Tree 12 := .close 16 0x8574854184ba54bab8a4b85485718541b46084ba8475a574b8547154b0544051
private theorem box22839_7_gram20_checked : box22839_7_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram20_run (by decide +kernel)

def box22839_7_gram18 : Tree 12 := .split 53 0xa78484bab854b46084bab854b05475326490b460321084bab854b05485712130321084bab8547154b460213084bab054b460b8958475b05460527532b960b4606540b054b4603210b9a6b062857164909540b2657154b054605275327351405185313250215065405310 4 5 (104814345689621) box22839_7_gram19 box22839_7_gram20
private theorem box22839_7_gram18_checked : box22839_7_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram18_run box22839_7_gram18_left_eq box22839_7_gram18_right_eq box22839_7_gram19_checked box22839_7_gram20_checked

private def box22839_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram17_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_7_gram21_run0 : Option (Grid 12) := box22839_7_gram21_run0Rows.map Grid.ofRows
private theorem box22839_7_gram21_run0_eq : (box22839_7_gram17_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_7_gram21_run0 := by decide +kernel

private theorem box22839_7_gram21_run : box22839_7_gram17_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_7_gram21_run0 :=
  box22839_7_gram21_run0_eq

private def box22839_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram21_run0 0 0 4 5 (104814345689621) false).map Grid.toRows)
private def box22839_7_gram21_left : Option (Grid 12) := box22839_7_gram21_leftRows.map Grid.ofRows
private theorem box22839_7_gram21_left_eq : splitChild? row22839Orientation.signs box22839_7_gram21_run0 0 0 4 5 (104814345689621) false = box22839_7_gram21_left := by decide +kernel

private def box22839_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram21_run0 0 0 4 5 (104814345689621) true).map Grid.toRows)
private def box22839_7_gram21_right : Option (Grid 12) := box22839_7_gram21_rightRows.map Grid.ofRows
private theorem box22839_7_gram21_right_eq : splitChild? row22839Orientation.signs box22839_7_gram21_run0 0 0 4 5 (104814345689621) true = box22839_7_gram21_right := by decide +kernel

private def box22839_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram21_left.bind (run row22839Orientation.signs 6 0xb265a3546540a74343514051))).map Grid.toRows)
private def box22839_7_gram22_run0 : Option (Grid 12) := box22839_7_gram22_run0Rows.map Grid.ofRows
private theorem box22839_7_gram22_run0_eq : (box22839_7_gram21_left.bind (run row22839Orientation.signs 6 0xb265a3546540a74343514051)) = box22839_7_gram22_run0 := by decide +kernel

private theorem box22839_7_gram22_run : box22839_7_gram21_left.bind (run row22839Orientation.signs 6 0xb265a3546540a74343514051) = box22839_7_gram22_run0 :=
  box22839_7_gram22_run0_eq

private def box22839_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram22_run0 0 0 0 5 (196042944126188) false).map Grid.toRows)
private def box22839_7_gram22_left : Option (Grid 12) := box22839_7_gram22_leftRows.map Grid.ofRows
private theorem box22839_7_gram22_left_eq : splitChild? row22839Orientation.signs box22839_7_gram22_run0 0 0 0 5 (196042944126188) false = box22839_7_gram22_left := by decide +kernel

private def box22839_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram22_run0 0 0 0 5 (196042944126188) true).map Grid.toRows)
private def box22839_7_gram22_right : Option (Grid 12) := box22839_7_gram22_rightRows.map Grid.ofRows
private theorem box22839_7_gram22_right_eq : splitChild? row22839Orientation.signs box22839_7_gram22_run0 0 0 0 5 (196042944126188) true = box22839_7_gram22_right := by decide +kernel

private def box22839_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram22_left.bind (run row22839Orientation.signs 32 0xa4b5b4a5a574a754b460a5b6a6b5a674a574b054b062764275326490b460425065403210a587b265a5734253a743b062605275327351435140513250215065405310))).map Grid.toRows)
private def box22839_7_gram23_run0 : Option (Grid 12) := box22839_7_gram23_run0Rows.map Grid.ofRows
private theorem box22839_7_gram23_run0_eq : (box22839_7_gram22_left.bind (run row22839Orientation.signs 32 0xa4b5b4a5a574a754b460a5b6a6b5a674a574b054b062764275326490b460425065403210a587b265a5734253a743b062605275327351435140513250215065405310)) = box22839_7_gram23_run0 := by decide +kernel

private def box22839_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram23_run0.bind (run row22839Orientation.signs 1 0xa4b5))).map Grid.toRows)
private def box22839_7_gram23_run32 : Option (Grid 12) := box22839_7_gram23_run32Rows.map Grid.ofRows
private theorem box22839_7_gram23_run32_eq : (box22839_7_gram23_run0.bind (run row22839Orientation.signs 1 0xa4b5)) = box22839_7_gram23_run32 := by decide +kernel

private theorem box22839_7_gram23_run : box22839_7_gram22_left.bind (run row22839Orientation.signs 33 0xa4b5b4a5a574a754b460a5b6a6b5a674a574b054b062764275326490b460425065403210a587b265a5734253a743b062605275327351435140513250215065405310) = box22839_7_gram23_run32 :=
  run_from_eq row22839Orientation.signs 32 1 0xa4b5b4a5a574a754b460a5b6a6b5a674a574b054b062764275326490b460425065403210a587b265a5734253a743b062605275327351435140513250215065405310 box22839_7_gram23_run0_eq (box22839_7_gram23_run32_eq)

def box22839_7_gram23 : Tree 12 := .close 33 0xa4b5b4a5a574a754b460a5b6a6b5a674a574b054b062764275326490b460425065403210a587b265a5734253a743b062605275327351435140513250215065405310
private theorem box22839_7_gram23_checked : box22839_7_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram23_run (by decide +kernel)

private def box22839_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram22_right.bind (run row22839Orientation.signs 23 0x6052a532753264903210b265a2746540a24360526490654042532153605265403210605243514051215065405310))).map Grid.toRows)
private def box22839_7_gram24_run0 : Option (Grid 12) := box22839_7_gram24_run0Rows.map Grid.ofRows
private theorem box22839_7_gram24_run0_eq : (box22839_7_gram22_right.bind (run row22839Orientation.signs 23 0x6052a532753264903210b265a2746540a24360526490654042532153605265403210605243514051215065405310)) = box22839_7_gram24_run0 := by decide +kernel

private theorem box22839_7_gram24_run : box22839_7_gram22_right.bind (run row22839Orientation.signs 23 0x6052a532753264903210b265a2746540a24360526490654042532153605265403210605243514051215065405310) = box22839_7_gram24_run0 :=
  box22839_7_gram24_run0_eq

private def box22839_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram24_run0 0 0 4 5 (99151622094934) false).map Grid.toRows)
private def box22839_7_gram24_left : Option (Grid 12) := box22839_7_gram24_leftRows.map Grid.ofRows
private theorem box22839_7_gram24_left_eq : splitChild? row22839Orientation.signs box22839_7_gram24_run0 0 0 4 5 (99151622094934) false = box22839_7_gram24_left := by decide +kernel

private def box22839_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram24_run0 0 0 4 5 (99151622094934) true).map Grid.toRows)
private def box22839_7_gram24_right : Option (Grid 12) := box22839_7_gram24_rightRows.map Grid.ofRows
private theorem box22839_7_gram24_right_eq : splitChild? row22839Orientation.signs box22839_7_gram24_run0 0 0 4 5 (99151622094934) true = box22839_7_gram24_right := by decide +kernel

private def box22839_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram24_left.bind (run row22839Orientation.signs 14 0x65baa5b6a6b5a674a574a754a74376426540a57473544253a7434351))).map Grid.toRows)
private def box22839_7_gram25_run0 : Option (Grid 12) := box22839_7_gram25_run0Rows.map Grid.ofRows
private theorem box22839_7_gram25_run0_eq : (box22839_7_gram24_left.bind (run row22839Orientation.signs 14 0x65baa5b6a6b5a674a574a754a74376426540a57473544253a7434351)) = box22839_7_gram25_run0 := by decide +kernel

private theorem box22839_7_gram25_run : box22839_7_gram24_left.bind (run row22839Orientation.signs 14 0x65baa5b6a6b5a674a574a754a74376426540a57473544253a7434351) = box22839_7_gram25_run0 :=
  box22839_7_gram25_run0_eq

def box22839_7_gram25 : Tree 12 := .close 14 0x65baa5b6a6b5a674a574a754a74376426540a57473544253a7434351
private theorem box22839_7_gram25_checked : box22839_7_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram25_run (by decide +kernel)

private def box22839_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram24_right.bind (run row22839Orientation.signs 20 0x54baa574a532b460a274a354b054a743a243b062a532b460b265a27473544253b062435140516540))).map Grid.toRows)
private def box22839_7_gram26_run0 : Option (Grid 12) := box22839_7_gram26_run0Rows.map Grid.ofRows
private theorem box22839_7_gram26_run0_eq : (box22839_7_gram24_right.bind (run row22839Orientation.signs 20 0x54baa574a532b460a274a354b054a743a243b062a532b460b265a27473544253b062435140516540)) = box22839_7_gram26_run0 := by decide +kernel

private theorem box22839_7_gram26_run : box22839_7_gram24_right.bind (run row22839Orientation.signs 20 0x54baa574a532b460a274a354b054a743a243b062a532b460b265a27473544253b062435140516540) = box22839_7_gram26_run0 :=
  box22839_7_gram26_run0_eq

def box22839_7_gram26 : Tree 12 := .close 20 0x54baa574a532b460a274a354b054a743a243b062a532b460b265a27473544253b062435140516540
private theorem box22839_7_gram26_checked : box22839_7_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram26_run (by decide +kernel)

def box22839_7_gram24 : Tree 12 := .split 23 0x6052a532753264903210b265a2746540a24360526490654042532153605265403210605243514051215065405310 4 5 (99151622094934) box22839_7_gram25 box22839_7_gram26
private theorem box22839_7_gram24_checked : box22839_7_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram24_run box22839_7_gram24_left_eq box22839_7_gram24_right_eq box22839_7_gram25_checked box22839_7_gram26_checked

def box22839_7_gram22 : Tree 12 := .split 6 0xb265a3546540a74343514051 0 5 (196042944126188) box22839_7_gram23 box22839_7_gram24
private theorem box22839_7_gram22_checked : box22839_7_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram22_run box22839_7_gram22_left_eq box22839_7_gram22_right_eq box22839_7_gram23_checked box22839_7_gram24_checked

private def box22839_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram21_right.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_7_gram27_run0 : Option (Grid 12) := box22839_7_gram27_run0Rows.map Grid.ofRows
private theorem box22839_7_gram27_run0_eq : (box22839_7_gram21_right.bind (run row22839Orientation.signs 1 0x4051)) = box22839_7_gram27_run0 := by decide +kernel

private theorem box22839_7_gram27_run : box22839_7_gram21_right.bind (run row22839Orientation.signs 1 0x4051) = box22839_7_gram27_run0 :=
  box22839_7_gram27_run0_eq

private def box22839_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram27_run0 0 0 0 5 (196042944126188) false).map Grid.toRows)
private def box22839_7_gram27_left : Option (Grid 12) := box22839_7_gram27_leftRows.map Grid.ofRows
private theorem box22839_7_gram27_left_eq : splitChild? row22839Orientation.signs box22839_7_gram27_run0 0 0 0 5 (196042944126188) false = box22839_7_gram27_left := by decide +kernel

private def box22839_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram27_run0 0 0 0 5 (196042944126188) true).map Grid.toRows)
private def box22839_7_gram27_right : Option (Grid 12) := box22839_7_gram27_rightRows.map Grid.ofRows
private theorem box22839_7_gram27_right_eq : splitChild? row22839Orientation.signs box22839_7_gram27_run0 0 0 0 5 (196042944126188) true = box22839_7_gram27_right := by decide +kernel

private def box22839_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram27_left.bind (run row22839Orientation.signs 32 0x41b5b485b185b175b8a4b7a4a7848574b8548541b46084bab895b0546490b960b460b095b0549853b062605285716490b4606540b9a68475b2657154b062605275326490954065403210b2656052735140518531215065405310))).map Grid.toRows)
private def box22839_7_gram28_run0 : Option (Grid 12) := box22839_7_gram28_run0Rows.map Grid.ofRows
private theorem box22839_7_gram28_run0_eq : (box22839_7_gram27_left.bind (run row22839Orientation.signs 32 0x41b5b485b185b175b8a4b7a4a7848574b8548541b46084bab895b0546490b960b460b095b0549853b062605285716490b4606540b9a68475b2657154b062605275326490954065403210b2656052735140518531215065405310)) = box22839_7_gram28_run0 := by decide +kernel

private def box22839_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram28_run0.bind (run row22839Orientation.signs 13 0x41b5b485b185b175b8a4b7a4a7848574b8548541b46084bab895))).map Grid.toRows)
private def box22839_7_gram28_run32 : Option (Grid 12) := box22839_7_gram28_run32Rows.map Grid.ofRows
private theorem box22839_7_gram28_run32_eq : (box22839_7_gram28_run0.bind (run row22839Orientation.signs 13 0x41b5b485b185b175b8a4b7a4a7848574b8548541b46084bab895)) = box22839_7_gram28_run32 := by decide +kernel

private theorem box22839_7_gram28_run : box22839_7_gram27_left.bind (run row22839Orientation.signs 45 0x41b5b485b185b175b8a4b7a4a7848574b8548541b46084bab895b0546490b960b460b095b0549853b062605285716490b4606540b9a68475b2657154b062605275326490954065403210b2656052735140518531215065405310) = box22839_7_gram28_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0x41b5b485b185b175b8a4b7a4a7848574b8548541b46084bab895b0546490b960b460b095b0549853b062605285716490b4606540b9a68475b2657154b062605275326490954065403210b2656052735140518531215065405310 box22839_7_gram28_run0_eq (box22839_7_gram28_run32_eq)

def box22839_7_gram28 : Tree 12 := .close 45 0x41b5b485b185b175b8a4b7a4a7848574b8548541b46084bab895b0546490b960b460b095b0549853b062605285716490b4606540b9a68475b2657154b062605275326490954065403210b2656052735140518531215065405310
private theorem box22839_7_gram28_checked : box22839_7_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram28_run (by decide +kernel)

private def box22839_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram27_right.bind (run row22839Orientation.signs 4 0x7532321021505310))).map Grid.toRows)
private def box22839_7_gram29_run0 : Option (Grid 12) := box22839_7_gram29_run0Rows.map Grid.ofRows
private theorem box22839_7_gram29_run0_eq : (box22839_7_gram27_right.bind (run row22839Orientation.signs 4 0x7532321021505310)) = box22839_7_gram29_run0 := by decide +kernel

private theorem box22839_7_gram29_run : box22839_7_gram27_right.bind (run row22839Orientation.signs 4 0x7532321021505310) = box22839_7_gram29_run0 :=
  box22839_7_gram29_run0_eq

private def box22839_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram29_run0 0 0 4 5 (110477069284307) false).map Grid.toRows)
private def box22839_7_gram29_left : Option (Grid 12) := box22839_7_gram29_leftRows.map Grid.ofRows
private theorem box22839_7_gram29_left_eq : splitChild? row22839Orientation.signs box22839_7_gram29_run0 0 0 4 5 (110477069284307) false = box22839_7_gram29_left := by decide +kernel

private def box22839_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram29_run0 0 0 4 5 (110477069284307) true).map Grid.toRows)
private def box22839_7_gram29_right : Option (Grid 12) := box22839_7_gram29_rightRows.map Grid.ofRows
private theorem box22839_7_gram29_right_eq : splitChild? row22839Orientation.signs box22839_7_gram29_run0 0 0 4 5 (110477069284307) true = box22839_7_gram29_right := by decide +kernel

private def box22839_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram29_left.bind (run row22839Orientation.signs 16 0x605264906540a3546052a5326540a274a354a743a24373547154425343514051))).map Grid.toRows)
private def box22839_7_gram30_run0 : Option (Grid 12) := box22839_7_gram30_run0Rows.map Grid.ofRows
private theorem box22839_7_gram30_run0_eq : (box22839_7_gram29_left.bind (run row22839Orientation.signs 16 0x605264906540a3546052a5326540a274a354a743a24373547154425343514051)) = box22839_7_gram30_run0 := by decide +kernel

private theorem box22839_7_gram30_run : box22839_7_gram29_left.bind (run row22839Orientation.signs 16 0x605264906540a3546052a5326540a274a354a743a24373547154425343514051) = box22839_7_gram30_run0 :=
  box22839_7_gram30_run0_eq

private def box22839_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram30_run0 0 0 0 5 (201393157260082) false).map Grid.toRows)
private def box22839_7_gram30_left : Option (Grid 12) := box22839_7_gram30_leftRows.map Grid.ofRows
private theorem box22839_7_gram30_left_eq : splitChild? row22839Orientation.signs box22839_7_gram30_run0 0 0 0 5 (201393157260082) false = box22839_7_gram30_left := by decide +kernel

private def box22839_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram30_run0 0 0 0 5 (201393157260082) true).map Grid.toRows)
private def box22839_7_gram30_right : Option (Grid 12) := box22839_7_gram30_rightRows.map Grid.ofRows
private theorem box22839_7_gram30_right_eq : splitChild? row22839Orientation.signs box22839_7_gram30_run0 0 0 0 5 (201393157260082) true = box22839_7_gram30_right := by decide +kernel

private def box22839_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram30_left.bind (run row22839Orientation.signs 32 0x9065609490646054649363526450654065baa5b6a6b5a674a574a74360527642a5327532732164904250954065403210a274a35473544253a24390436052753273514351405142503250215065405310))).map Grid.toRows)
private def box22839_7_gram31_run0 : Option (Grid 12) := box22839_7_gram31_run0Rows.map Grid.ofRows
private theorem box22839_7_gram31_run0_eq : (box22839_7_gram30_left.bind (run row22839Orientation.signs 32 0x9065609490646054649363526450654065baa5b6a6b5a674a574a74360527642a5327532732164904250954065403210a274a35473544253a24390436052753273514351405142503250215065405310)) = box22839_7_gram31_run0 := by decide +kernel

private def box22839_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram31_run0.bind (run row22839Orientation.signs 8 0x90656094906460546493635264506540))).map Grid.toRows)
private def box22839_7_gram31_run32 : Option (Grid 12) := box22839_7_gram31_run32Rows.map Grid.ofRows
private theorem box22839_7_gram31_run32_eq : (box22839_7_gram31_run0.bind (run row22839Orientation.signs 8 0x90656094906460546493635264506540)) = box22839_7_gram31_run32 := by decide +kernel

private theorem box22839_7_gram31_run : box22839_7_gram30_left.bind (run row22839Orientation.signs 40 0x9065609490646054649363526450654065baa5b6a6b5a674a574a74360527642a5327532732164904250954065403210a274a35473544253a24390436052753273514351405142503250215065405310) = box22839_7_gram31_run32 :=
  run_from_eq row22839Orientation.signs 32 8 0x9065609490646054649363526450654065baa5b6a6b5a674a574a74360527642a5327532732164904250954065403210a274a35473544253a24390436052753273514351405142503250215065405310 box22839_7_gram31_run0_eq (box22839_7_gram31_run32_eq)

def box22839_7_gram31 : Tree 12 := .close 40 0x9065609490646054649363526450654065baa5b6a6b5a674a574a74360527642a5327532732164904250954065403210a274a35473544253a24390436052753273514351405142503250215065405310
private theorem box22839_7_gram31_checked : box22839_7_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram31_run (by decide +kernel)

private def box22839_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram30_right.bind (run row22839Orientation.signs 32 0xa4b5b4a5a574a754b460a5b6a6b5a674a574b054a743b04360527642a5327532649065403210b495a274b354a35473544253a7439543a24390436052a53275324351405173214250325021505310))).map Grid.toRows)
private def box22839_7_gram32_run0 : Option (Grid 12) := box22839_7_gram32_run0Rows.map Grid.ofRows
private theorem box22839_7_gram32_run0_eq : (box22839_7_gram30_right.bind (run row22839Orientation.signs 32 0xa4b5b4a5a574a754b460a5b6a6b5a674a574b054a743b04360527642a5327532649065403210b495a274b354a35473544253a7439543a24390436052a53275324351405173214250325021505310)) = box22839_7_gram32_run0 := by decide +kernel

private def box22839_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram32_run0.bind (run row22839Orientation.signs 7 0xa4b5b4a5a574a754b460a5b6a6b5))).map Grid.toRows)
private def box22839_7_gram32_run32 : Option (Grid 12) := box22839_7_gram32_run32Rows.map Grid.ofRows
private theorem box22839_7_gram32_run32_eq : (box22839_7_gram32_run0.bind (run row22839Orientation.signs 7 0xa4b5b4a5a574a754b460a5b6a6b5)) = box22839_7_gram32_run32 := by decide +kernel

private theorem box22839_7_gram32_run : box22839_7_gram30_right.bind (run row22839Orientation.signs 39 0xa4b5b4a5a574a754b460a5b6a6b5a674a574b054a743b04360527642a5327532649065403210b495a274b354a35473544253a7439543a24390436052a53275324351405173214250325021505310) = box22839_7_gram32_run32 :=
  run_from_eq row22839Orientation.signs 32 7 0xa4b5b4a5a574a754b460a5b6a6b5a674a574b054a743b04360527642a5327532649065403210b495a274b354a35473544253a7439543a24390436052a53275324351405173214250325021505310 box22839_7_gram32_run0_eq (box22839_7_gram32_run32_eq)

def box22839_7_gram32 : Tree 12 := .close 39 0xa4b5b4a5a574a754b460a5b6a6b5a674a574b054a743b04360527642a5327532649065403210b495a274b354a35473544253a7439543a24390436052a53275324351405173214250325021505310
private theorem box22839_7_gram32_checked : box22839_7_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram32_run (by decide +kernel)

def box22839_7_gram30 : Tree 12 := .split 16 0x605264906540a3546052a5326540a274a354a743a24373547154425343514051 0 5 (201393157260082) box22839_7_gram31 box22839_7_gram32
private theorem box22839_7_gram30_checked : box22839_7_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram30_run box22839_7_gram30_left_eq box22839_7_gram30_right_eq box22839_7_gram31_checked box22839_7_gram32_checked

private theorem box22839_7_gram33_run : box22839_7_gram29_right.bind (run row22839Orientation.signs 0 0x0) = box22839_7_gram29_right :=
  run_from_zero row22839Orientation.signs 0 box22839_7_gram29_right

private def box22839_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram29_right 0 0 0 5 (201393157260082) false).map Grid.toRows)
private def box22839_7_gram33_left : Option (Grid 12) := box22839_7_gram33_leftRows.map Grid.ofRows
private theorem box22839_7_gram33_left_eq : splitChild? row22839Orientation.signs box22839_7_gram29_right 0 0 0 5 (201393157260082) false = box22839_7_gram33_left := by decide +kernel

private def box22839_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_7_gram29_right 0 0 0 5 (201393157260082) true).map Grid.toRows)
private def box22839_7_gram33_right : Option (Grid 12) := box22839_7_gram33_rightRows.map Grid.ofRows
private theorem box22839_7_gram33_right_eq : splitChild? row22839Orientation.signs box22839_7_gram29_right 0 0 0 5 (201393157260082) true = box22839_7_gram33_right := by decide +kernel

private def box22839_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram33_left.bind (run row22839Orientation.signs 31 0x84bab895b8a49853853284328271b960b4608430b0957154b0544253b0437532732164903210b9a6b495b354954390436052435140512150954065405310))).map Grid.toRows)
private def box22839_7_gram34_run0 : Option (Grid 12) := box22839_7_gram34_run0Rows.map Grid.ofRows
private theorem box22839_7_gram34_run0_eq : (box22839_7_gram33_left.bind (run row22839Orientation.signs 31 0x84bab895b8a49853853284328271b960b4608430b0957154b0544253b0437532732164903210b9a6b495b354954390436052435140512150954065405310)) = box22839_7_gram34_run0 := by decide +kernel

private theorem box22839_7_gram34_run : box22839_7_gram33_left.bind (run row22839Orientation.signs 31 0x84bab895b8a49853853284328271b960b4608430b0957154b0544253b0437532732164903210b9a6b495b354954390436052435140512150954065405310) = box22839_7_gram34_run0 :=
  box22839_7_gram34_run0_eq

def box22839_7_gram34 : Tree 12 := .close 31 0x84bab895b8a49853853284328271b960b4608430b0957154b0544253b0437532732164903210b9a6b495b354954390436052435140512150954065405310
private theorem box22839_7_gram34_checked : box22839_7_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box22839_7_gram34_run (by decide +kernel)

private def box22839_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_7_gram33_right.bind (run row22839Orientation.signs 23 0x84bab895b8a49853853284328271b960b4608430b0957154b0544253b0433210b9a6b35495434351405121505310))).map Grid.toRows)
private def box22839_7_gram35_run0 : Option (Grid 12) := box22839_7_gram35_run0Rows.map Grid.ofRows
private theorem box22839_7_gram35_run0_eq : (box22839_7_gram33_right.bind (run row22839Orientation.signs 23 0x84bab895b8a49853853284328271b960b4608430b0957154b0544253b0433210b9a6b35495434351405121505310)) = box22839_7_gram35_run0 := by decide +kernel

private theorem box22839_7_gram35_run : box22839_7_gram33_right.bind (run row22839Orientation.signs 23 0x84bab895b8a49853853284328271b960b4608430b0957154b0544253b0433210b9a6b35495434351405121505310) = box22839_7_gram35_run0 :=
  box22839_7_gram35_run0_eq

def box22839_7_gram35 : Tree 12 := .close 23 0x84bab895b8a49853853284328271b960b4608430b0957154b0544253b0433210b9a6b35495434351405121505310
private theorem box22839_7_gram35_checked : box22839_7_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box22839_7_gram35_run (by decide +kernel)

def box22839_7_gram33 : Tree 12 := .split 0 0x0 0 5 (201393157260082) box22839_7_gram34 box22839_7_gram35
private theorem box22839_7_gram33_checked : box22839_7_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram33_run box22839_7_gram33_left_eq box22839_7_gram33_right_eq box22839_7_gram34_checked box22839_7_gram35_checked

def box22839_7_gram29 : Tree 12 := .split 4 0x7532321021505310 4 5 (110477069284307) box22839_7_gram30 box22839_7_gram33
private theorem box22839_7_gram29_checked : box22839_7_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram29_run box22839_7_gram29_left_eq box22839_7_gram29_right_eq box22839_7_gram30_checked box22839_7_gram33_checked

def box22839_7_gram27 : Tree 12 := .split 1 0x4051 0 5 (196042944126188) box22839_7_gram28 box22839_7_gram29
private theorem box22839_7_gram27_checked : box22839_7_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram27_run box22839_7_gram27_left_eq box22839_7_gram27_right_eq box22839_7_gram28_checked box22839_7_gram29_checked

def box22839_7_gram21 : Tree 12 := .split 1 0x5310 4 5 (104814345689621) box22839_7_gram22 box22839_7_gram27
private theorem box22839_7_gram21_checked : box22839_7_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram21_run box22839_7_gram21_left_eq box22839_7_gram21_right_eq box22839_7_gram22_checked box22839_7_gram27_checked

def box22839_7_gram17 : Tree 12 := .split 2 0x64904051 0 5 (185342517858401) box22839_7_gram18 box22839_7_gram21
private theorem box22839_7_gram17_checked : box22839_7_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram17_run box22839_7_gram17_left_eq box22839_7_gram17_right_eq box22839_7_gram18_checked box22839_7_gram21_checked

def box22839_7_gram11 : Tree 12 := .split 3 0xb39663526540 4 5 (93488898500248) box22839_7_gram12 box22839_7_gram17
private theorem box22839_7_gram11_checked : box22839_7_gram11.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram11_run box22839_7_gram11_left_eq box22839_7_gram11_right_eq box22839_7_gram12_checked box22839_7_gram17_checked

def box22839_7_gram9 : Tree 12 := .split 0 0x0 0 5 (163941665322826) box22839_7_gram10 box22839_7_gram11
private theorem box22839_7_gram9_checked : box22839_7_gram9.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box22839_7_gram9_run box22839_7_gram9_left_eq box22839_7_gram9_right_eq box22839_7_gram10_checked box22839_7_gram11_checked

def box22839_7_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210954121303210 4 5 (70838004121503) box22839_7_gram2 box22839_7_gram9
theorem box22839_7_gram1_checked : box22839_7_gram1.checkToFrom row22839Orientation.signs (fun _ => false) box22839_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box22839_7_gram1_run box22839_7_gram1_left_eq box22839_7_gram1_right_eq box22839_7_gram2_checked box22839_7_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
