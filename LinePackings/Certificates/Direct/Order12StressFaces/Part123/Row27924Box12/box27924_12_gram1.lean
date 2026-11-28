module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12.Bounds

/-! # Gram checks for row 27924 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram0_left.bind (run row27924Orientation.signs 12 0x321092832130321021303210502121303210213082713271))).map Grid.toRows)
private def box27924_12_gram1_run0 : Option (Grid 12) := box27924_12_gram1_run0Rows.map Grid.ofRows
private theorem box27924_12_gram1_run0_eq : (box27924_12_gram0_left.bind (run row27924Orientation.signs 12 0x321092832130321021303210502121303210213082713271)) = box27924_12_gram1_run0 := by decide +kernel

private theorem box27924_12_gram1_run : box27924_12_gram0_left.bind (run row27924Orientation.signs 12 0x321092832130321021303210502121303210213082713271) = box27924_12_gram1_run0 :=
  box27924_12_gram1_run0_eq

private def box27924_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram1_run0 0 0 3 7 (74972128164143) false).map Grid.toRows)
private def box27924_12_gram1_left : Option (Grid 12) := box27924_12_gram1_leftRows.map Grid.ofRows
private theorem box27924_12_gram1_left_eq : splitChild? row27924Orientation.signs box27924_12_gram1_run0 0 0 3 7 (74972128164143) false = box27924_12_gram1_left := by decide +kernel

private def box27924_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram1_run0 0 0 3 7 (74972128164143) true).map Grid.toRows)
private def box27924_12_gram1_right : Option (Grid 12) := box27924_12_gram1_rightRows.map Grid.ofRows
private theorem box27924_12_gram1_right_eq : splitChild? row27924Orientation.signs box27924_12_gram1_run0 0 0 3 7 (74972128164143) true = box27924_12_gram1_right := by decide +kernel

private theorem box27924_12_gram2_run : box27924_12_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_12_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_12_gram1_left

private def box27924_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram1_left 0 0 1 7 (-147308797022951) false).map Grid.toRows)
private def box27924_12_gram2_left : Option (Grid 12) := box27924_12_gram2_leftRows.map Grid.ofRows
private theorem box27924_12_gram2_left_eq : splitChild? row27924Orientation.signs box27924_12_gram1_left 0 0 1 7 (-147308797022951) false = box27924_12_gram2_left := by decide +kernel

private def box27924_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram1_left 0 0 1 7 (-147308797022951) true).map Grid.toRows)
private def box27924_12_gram2_right : Option (Grid 12) := box27924_12_gram2_rightRows.map Grid.ofRows
private theorem box27924_12_gram2_right_eq : splitChild? row27924Orientation.signs box27924_12_gram1_left 0 0 1 7 (-147308797022951) true = box27924_12_gram2_right := by decide +kernel

private def box27924_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram2_left.bind (run row27924Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27924_12_gram3_run0 : Option (Grid 12) := box27924_12_gram3_run0Rows.map Grid.ofRows
private theorem box27924_12_gram3_run0_eq : (box27924_12_gram2_left.bind (run row27924Orientation.signs 1 0x3271)) = box27924_12_gram3_run0 := by decide +kernel

private theorem box27924_12_gram3_run : box27924_12_gram2_left.bind (run row27924Orientation.signs 1 0x3271) = box27924_12_gram3_run0 :=
  box27924_12_gram3_run0_eq

def box27924_12_gram3 : Tree 12 := .close 1 0x3271
private theorem box27924_12_gram3_checked : box27924_12_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram3_run (by decide +kernel)

private def box27924_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram2_right.bind (run row27924Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27924_12_gram4_run0 : Option (Grid 12) := box27924_12_gram4_run0Rows.map Grid.ofRows
private theorem box27924_12_gram4_run0_eq : (box27924_12_gram2_right.bind (run row27924Orientation.signs 2 0x85415471)) = box27924_12_gram4_run0 := by decide +kernel

private theorem box27924_12_gram4_run : box27924_12_gram2_right.bind (run row27924Orientation.signs 2 0x85415471) = box27924_12_gram4_run0 :=
  box27924_12_gram4_run0_eq

private def box27924_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram4_run0 0 0 3 7 (50780144824300) false).map Grid.toRows)
private def box27924_12_gram4_left : Option (Grid 12) := box27924_12_gram4_leftRows.map Grid.ofRows
private theorem box27924_12_gram4_left_eq : splitChild? row27924Orientation.signs box27924_12_gram4_run0 0 0 3 7 (50780144824300) false = box27924_12_gram4_left := by decide +kernel

private def box27924_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram4_run0 0 0 3 7 (50780144824300) true).map Grid.toRows)
private def box27924_12_gram4_right : Option (Grid 12) := box27924_12_gram4_rightRows.map Grid.ofRows
private theorem box27924_12_gram4_right_eq : splitChild? row27924Orientation.signs box27924_12_gram4_run0 0 0 3 7 (50780144824300) true = box27924_12_gram4_right := by decide +kernel

private def box27924_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram4_left.bind (run row27924Orientation.signs 2 0x43509783))).map Grid.toRows)
private def box27924_12_gram5_run0 : Option (Grid 12) := box27924_12_gram5_run0Rows.map Grid.ofRows
private theorem box27924_12_gram5_run0_eq : (box27924_12_gram4_left.bind (run row27924Orientation.signs 2 0x43509783)) = box27924_12_gram5_run0 := by decide +kernel

private theorem box27924_12_gram5_run : box27924_12_gram4_left.bind (run row27924Orientation.signs 2 0x43509783) = box27924_12_gram5_run0 :=
  box27924_12_gram5_run0_eq

private def box27924_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram5_run0 0 0 1 7 (-130127512661546) false).map Grid.toRows)
private def box27924_12_gram5_left : Option (Grid 12) := box27924_12_gram5_leftRows.map Grid.ofRows
private theorem box27924_12_gram5_left_eq : splitChild? row27924Orientation.signs box27924_12_gram5_run0 0 0 1 7 (-130127512661546) false = box27924_12_gram5_left := by decide +kernel

private def box27924_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram5_run0 0 0 1 7 (-130127512661546) true).map Grid.toRows)
private def box27924_12_gram5_right : Option (Grid 12) := box27924_12_gram5_rightRows.map Grid.ofRows
private theorem box27924_12_gram5_right_eq : splitChild? row27924Orientation.signs box27924_12_gram5_run0 0 0 1 7 (-130127512661546) true = box27924_12_gram5_right := by decide +kernel

private def box27924_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram5_left.bind (run row27924Orientation.signs 32 0x21a8a265a17465b3a79381a2a392a192a54292a163a5a365a265a58465b3a562635265b3527363529132a28142318521532121304310321065b392835273635253212130321065b3527363526532532143502130632032105273605242514051a541854150414031532150214350213032102173507354714371827132717031))).map Grid.toRows)
private def box27924_12_gram6_run0 : Option (Grid 12) := box27924_12_gram6_run0Rows.map Grid.ofRows
private theorem box27924_12_gram6_run0_eq : (box27924_12_gram5_left.bind (run row27924Orientation.signs 32 0x21a8a265a17465b3a79381a2a392a192a54292a163a5a365a265a58465b3a562635265b3527363529132a28142318521532121304310321065b392835273635253212130321065b3527363526532532143502130632032105273605242514051a541854150414031532150214350213032102173507354714371827132717031)) = box27924_12_gram6_run0 := by decide +kernel

private def box27924_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram6_run0.bind (run row27924Orientation.signs 32 0x21a8a265a17465b3a79381a2a392a192a54292a163a5a365a265a58465b3a562635265b3527363529132a28142318521532121304310321065b3928352736352))).map Grid.toRows)
private def box27924_12_gram6_run32 : Option (Grid 12) := box27924_12_gram6_run32Rows.map Grid.ofRows
private theorem box27924_12_gram6_run32_eq : (box27924_12_gram6_run0.bind (run row27924Orientation.signs 32 0x21a8a265a17465b3a79381a2a392a192a54292a163a5a365a265a58465b3a562635265b3527363529132a28142318521532121304310321065b3928352736352)) = box27924_12_gram6_run32 := by decide +kernel

private theorem box27924_12_gram6_run : box27924_12_gram5_left.bind (run row27924Orientation.signs 64 0x21a8a265a17465b3a79381a2a392a192a54292a163a5a365a265a58465b3a562635265b3527363529132a28142318521532121304310321065b392835273635253212130321065b3527363526532532143502130632032105273605242514051a541854150414031532150214350213032102173507354714371827132717031) = box27924_12_gram6_run32 :=
  run_from_eq row27924Orientation.signs 32 32 0x21a8a265a17465b3a79381a2a392a192a54292a163a5a365a265a58465b3a562635265b3527363529132a28142318521532121304310321065b392835273635253212130321065b3527363526532532143502130632032105273605242514051a541854150414031532150214350213032102173507354714371827132717031 box27924_12_gram6_run0_eq (box27924_12_gram6_run32_eq)

def box27924_12_gram6 : Tree 12 := .close 64 0x21a8a265a17465b3a79381a2a392a192a54292a163a5a365a265a58465b3a562635265b3527363529132a28142318521532121304310321065b392835273635253212130321065b3527363526532532143502130632032105273605242514051a541854150414031532150214350213032102173507354714371827132717031
private theorem box27924_12_gram6_checked : box27924_12_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram6_run (by decide +kernel)

private def box27924_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram5_right.bind (run row27924Orientation.signs 8 0x605252735073a5415341547143717031))).map Grid.toRows)
private def box27924_12_gram7_run0 : Option (Grid 12) := box27924_12_gram7_run0Rows.map Grid.ofRows
private theorem box27924_12_gram7_run0_eq : (box27924_12_gram5_right.bind (run row27924Orientation.signs 8 0x605252735073a5415341547143717031)) = box27924_12_gram7_run0 := by decide +kernel

private theorem box27924_12_gram7_run : box27924_12_gram5_right.bind (run row27924Orientation.signs 8 0x605252735073a5415341547143717031) = box27924_12_gram7_run0 :=
  box27924_12_gram7_run0_eq

private def box27924_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram7_run0 0 0 3 7 (38684153154379) false).map Grid.toRows)
private def box27924_12_gram7_left : Option (Grid 12) := box27924_12_gram7_leftRows.map Grid.ofRows
private theorem box27924_12_gram7_left_eq : splitChild? row27924Orientation.signs box27924_12_gram7_run0 0 0 3 7 (38684153154379) false = box27924_12_gram7_left := by decide +kernel

private def box27924_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram7_run0 0 0 3 7 (38684153154379) true).map Grid.toRows)
private def box27924_12_gram7_right : Option (Grid 12) := box27924_12_gram7_rightRows.map Grid.ofRows
private theorem box27924_12_gram7_right_eq : splitChild? row27924Orientation.signs box27924_12_gram7_run0 0 0 3 7 (38684153154379) true = box27924_12_gram7_right := by decide +kernel

private def box27924_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram7_left.bind (run row27924Orientation.signs 11 0xb397b753b397b753b397b75391535341978395734371))).map Grid.toRows)
private def box27924_12_gram8_run0 : Option (Grid 12) := box27924_12_gram8_run0Rows.map Grid.ofRows
private theorem box27924_12_gram8_run0_eq : (box27924_12_gram7_left.bind (run row27924Orientation.signs 11 0xb397b753b397b753b397b75391535341978395734371)) = box27924_12_gram8_run0 := by decide +kernel

private theorem box27924_12_gram8_run : box27924_12_gram7_left.bind (run row27924Orientation.signs 11 0xb397b753b397b753b397b75391535341978395734371) = box27924_12_gram8_run0 :=
  box27924_12_gram8_run0_eq

private def box27924_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram8_run0 0 0 1 7 (-121536870480843) false).map Grid.toRows)
private def box27924_12_gram8_left : Option (Grid 12) := box27924_12_gram8_leftRows.map Grid.ofRows
private theorem box27924_12_gram8_left_eq : splitChild? row27924Orientation.signs box27924_12_gram8_run0 0 0 1 7 (-121536870480843) false = box27924_12_gram8_left := by decide +kernel

private def box27924_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_12_gram8_run0 0 0 1 7 (-121536870480843) true).map Grid.toRows)
private def box27924_12_gram8_right : Option (Grid 12) := box27924_12_gram8_rightRows.map Grid.ofRows
private theorem box27924_12_gram8_right_eq : splitChild? row27924Orientation.signs box27924_12_gram8_run0 0 0 1 7 (-121536870480843) true = box27924_12_gram8_right := by decide +kernel

private def box27924_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram8_left.bind (run row27924Orientation.signs 32 0xa074a054a5b3a793a392a0927092a372a072ba6292a1a291ba2121303210a2b6b2a6b175ba84a174b873b2739273b753b453a592a19292a1a28121303210a7b9a5b9b397a2b6b4754375ba84b8739573b27392735273b753b453ba4353414031502121303210b475a38490839173217380735471437132717031))).map Grid.toRows)
private def box27924_12_gram9_run0 : Option (Grid 12) := box27924_12_gram9_run0Rows.map Grid.ofRows
private theorem box27924_12_gram9_run0_eq : (box27924_12_gram8_left.bind (run row27924Orientation.signs 32 0xa074a054a5b3a793a392a0927092a372a072ba6292a1a291ba2121303210a2b6b2a6b175ba84a174b873b2739273b753b453a592a19292a1a28121303210a7b9a5b9b397a2b6b4754375ba84b8739573b27392735273b753b453ba4353414031502121303210b475a38490839173217380735471437132717031)) = box27924_12_gram9_run0 := by decide +kernel

private def box27924_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram9_run0.bind (run row27924Orientation.signs 29 0xa074a054a5b3a793a392a0927092a372a072ba6292a1a291ba2121303210a2b6b2a6b175ba84a174b873b2739273b753b453a592a19292a1a281))).map Grid.toRows)
private def box27924_12_gram9_run32 : Option (Grid 12) := box27924_12_gram9_run32Rows.map Grid.ofRows
private theorem box27924_12_gram9_run32_eq : (box27924_12_gram9_run0.bind (run row27924Orientation.signs 29 0xa074a054a5b3a793a392a0927092a372a072ba6292a1a291ba2121303210a2b6b2a6b175ba84a174b873b2739273b753b453a592a19292a1a281)) = box27924_12_gram9_run32 := by decide +kernel

private theorem box27924_12_gram9_run : box27924_12_gram8_left.bind (run row27924Orientation.signs 61 0xa074a054a5b3a793a392a0927092a372a072ba6292a1a291ba2121303210a2b6b2a6b175ba84a174b873b2739273b753b453a592a19292a1a28121303210a7b9a5b9b397a2b6b4754375ba84b8739573b27392735273b753b453ba4353414031502121303210b475a38490839173217380735471437132717031) = box27924_12_gram9_run32 :=
  run_from_eq row27924Orientation.signs 32 29 0xa074a054a5b3a793a392a0927092a372a072ba6292a1a291ba2121303210a2b6b2a6b175ba84a174b873b2739273b753b453a592a19292a1a28121303210a7b9a5b9b397a2b6b4754375ba84b8739573b27392735273b753b453ba4353414031502121303210b475a38490839173217380735471437132717031 box27924_12_gram9_run0_eq (box27924_12_gram9_run32_eq)

def box27924_12_gram9 : Tree 12 := .close 61 0xa074a054a5b3a793a392a0927092a372a072ba6292a1a291ba2121303210a2b6b2a6b175ba84a174b873b2739273b753b453a592a19292a1a28121303210a7b9a5b9b397a2b6b4754375ba84b8739573b27392735273b753b453ba4353414031502121303210b475a38490839173217380735471437132717031
private theorem box27924_12_gram9_checked : box27924_12_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27924_12_gram9_run (by decide +kernel)

private def box27924_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram8_right.bind (run row27924Orientation.signs 32 0x908380737092907292a12190a2b6a174a793b273ba53b753a543a592a192a35292a1a28153412130a5b9b397a2b64375ba84b8739573b27392735273b753b453ba4353413270b475908391738073547143717031))).map Grid.toRows)
private def box27924_12_gram10_run0 : Option (Grid 12) := box27924_12_gram10_run0Rows.map Grid.ofRows
private theorem box27924_12_gram10_run0_eq : (box27924_12_gram8_right.bind (run row27924Orientation.signs 32 0x908380737092907292a12190a2b6a174a793b273ba53b753a543a592a192a35292a1a28153412130a5b9b397a2b64375ba84b8739573b27392735273b753b453ba4353413270b475908391738073547143717031)) = box27924_12_gram10_run0 := by decide +kernel

private def box27924_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram10_run0.bind (run row27924Orientation.signs 10 0x908380737092907292a12190a2b6a174a793b273))).map Grid.toRows)
private def box27924_12_gram10_run32 : Option (Grid 12) := box27924_12_gram10_run32Rows.map Grid.ofRows
private theorem box27924_12_gram10_run32_eq : (box27924_12_gram10_run0.bind (run row27924Orientation.signs 10 0x908380737092907292a12190a2b6a174a793b273)) = box27924_12_gram10_run32 := by decide +kernel

private theorem box27924_12_gram10_run : box27924_12_gram8_right.bind (run row27924Orientation.signs 42 0x908380737092907292a12190a2b6a174a793b273ba53b753a543a592a192a35292a1a28153412130a5b9b397a2b64375ba84b8739573b27392735273b753b453ba4353413270b475908391738073547143717031) = box27924_12_gram10_run32 :=
  run_from_eq row27924Orientation.signs 32 10 0x908380737092907292a12190a2b6a174a793b273ba53b753a543a592a192a35292a1a28153412130a5b9b397a2b64375ba84b8739573b27392735273b753b453ba4353413270b475908391738073547143717031 box27924_12_gram10_run0_eq (box27924_12_gram10_run32_eq)

def box27924_12_gram10 : Tree 12 := .close 42 0x908380737092907292a12190a2b6a174a793b273ba53b753a543a592a192a35292a1a28153412130a5b9b397a2b64375ba84b8739573b27392735273b753b453ba4353413270b475908391738073547143717031
private theorem box27924_12_gram10_checked : box27924_12_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram10_run (by decide +kernel)

def box27924_12_gram8 : Tree 12 := .split 11 0xb397b753b397b753b397b75391535341978395734371 1 7 (-121536870480843) box27924_12_gram9 box27924_12_gram10
private theorem box27924_12_gram8_checked : box27924_12_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram8_run box27924_12_gram8_left_eq box27924_12_gram8_right_eq box27924_12_gram9_checked box27924_12_gram10_checked

private def box27924_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram7_right.bind (run row27924Orientation.signs 32 0x21a5a265a574a17465b3a7935273a562a3526352a29121303210b39792b6b265a26565b3b27392735273b753a56296526352a291962121303210b397a2b665b3b27392735273b75363526152ba9021303210b397a08465b3957352739173b0738073b75365b26352a0414031213063203210b39791759783b27352732173b753b253437132717031))).map Grid.toRows)
private def box27924_12_gram11_run0 : Option (Grid 12) := box27924_12_gram11_run0Rows.map Grid.ofRows
private theorem box27924_12_gram11_run0_eq : (box27924_12_gram7_right.bind (run row27924Orientation.signs 32 0x21a5a265a574a17465b3a7935273a562a3526352a29121303210b39792b6b265a26565b3b27392735273b753a56296526352a291962121303210b397a2b665b3b27392735273b75363526152ba9021303210b397a08465b3957352739173b0738073b75365b26352a0414031213063203210b39791759783b27352732173b753b253437132717031)) = box27924_12_gram11_run0 := by decide +kernel

private def box27924_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram11_run0.bind (run row27924Orientation.signs 32 0x21a5a265a574a17465b3a7935273a562a3526352a29121303210b39792b6b265a26565b3b27392735273b753a56296526352a291962121303210b397a2b665b3b27392735273b753))).map Grid.toRows)
private def box27924_12_gram11_run32 : Option (Grid 12) := box27924_12_gram11_run32Rows.map Grid.ofRows
private theorem box27924_12_gram11_run32_eq : (box27924_12_gram11_run0.bind (run row27924Orientation.signs 32 0x21a5a265a574a17465b3a7935273a562a3526352a29121303210b39792b6b265a26565b3b27392735273b753a56296526352a291962121303210b397a2b665b3b27392735273b753)) = box27924_12_gram11_run32 := by decide +kernel

private def box27924_12_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram11_run32.bind (run row27924Orientation.signs 4 0x21a5a265a574a174))).map Grid.toRows)
private def box27924_12_gram11_run64 : Option (Grid 12) := box27924_12_gram11_run64Rows.map Grid.ofRows
private theorem box27924_12_gram11_run64_eq : (box27924_12_gram11_run32.bind (run row27924Orientation.signs 4 0x21a5a265a574a174)) = box27924_12_gram11_run64 := by decide +kernel

private theorem box27924_12_gram11_run : box27924_12_gram7_right.bind (run row27924Orientation.signs 68 0x21a5a265a574a17465b3a7935273a562a3526352a29121303210b39792b6b265a26565b3b27392735273b753a56296526352a291962121303210b397a2b665b3b27392735273b75363526152ba9021303210b397a08465b3957352739173b0738073b75365b26352a0414031213063203210b39791759783b27352732173b753b253437132717031) = box27924_12_gram11_run64 :=
  run_from_eq row27924Orientation.signs 32 36 0x21a5a265a574a17465b3a7935273a562a3526352a29121303210b39792b6b265a26565b3b27392735273b753a56296526352a291962121303210b397a2b665b3b27392735273b75363526152ba9021303210b397a08465b3957352739173b0738073b75365b26352a0414031213063203210b39791759783b27352732173b753b253437132717031 box27924_12_gram11_run0_eq (run_from_eq row27924Orientation.signs 32 4 0x21a5a265a574a17465b3a7935273a562a3526352a29121303210b39792b6b265a26565b3b27392735273b753a56296526352a291962121303210b397a2b665b3b27392735273b753 box27924_12_gram11_run32_eq (box27924_12_gram11_run64_eq))

def box27924_12_gram11 : Tree 12 := .close 68 0x21a5a265a574a17465b3a7935273a562a3526352a29121303210b39792b6b265a26565b3b27392735273b753a56296526352a291962121303210b397a2b665b3b27392735273b75363526152ba9021303210b397a08465b3957352739173b0738073b75365b26352a0414031213063203210b39791759783b27352732173b753b253437132717031
private theorem box27924_12_gram11_checked : box27924_12_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram11_run (by decide +kernel)

def box27924_12_gram7 : Tree 12 := .split 8 0x605252735073a5415341547143717031 3 7 (38684153154379) box27924_12_gram8 box27924_12_gram11
private theorem box27924_12_gram7_checked : box27924_12_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram7_run box27924_12_gram7_left_eq box27924_12_gram7_right_eq box27924_12_gram8_checked box27924_12_gram11_checked

def box27924_12_gram5 : Tree 12 := .split 2 0x43509783 1 7 (-130127512661546) box27924_12_gram6 box27924_12_gram7
private theorem box27924_12_gram5_checked : box27924_12_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram5_run box27924_12_gram5_left_eq box27924_12_gram5_right_eq box27924_12_gram6_checked box27924_12_gram7_checked

private def box27924_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram4_right.bind (run row27924Orientation.signs 32 0xa265a25465b3a5626352a28154714251a5415287a18465b3857382738172a162635261527132a2815471854153212130321061a85287a18465b38573827365b2817271328541862153212130632061203210528785738273b25386728172635261526052853254715321213032108273527350737132532121303210527353212130321076b997832173b75332717031))).map Grid.toRows)
private def box27924_12_gram12_run0 : Option (Grid 12) := box27924_12_gram12_run0Rows.map Grid.ofRows
private theorem box27924_12_gram12_run0_eq : (box27924_12_gram4_right.bind (run row27924Orientation.signs 32 0xa265a25465b3a5626352a28154714251a5415287a18465b3857382738172a162635261527132a2815471854153212130321061a85287a18465b38573827365b2817271328541862153212130632061203210528785738273b25386728172635261526052853254715321213032108273527350737132532121303210527353212130321076b997832173b75332717031)) = box27924_12_gram12_run0 := by decide +kernel

private def box27924_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram12_run0.bind (run row27924Orientation.signs 32 0xa265a25465b3a5626352a28154714251a5415287a18465b3857382738172a162635261527132a2815471854153212130321061a85287a18465b38573827365b281727132854186215321213063206120))).map Grid.toRows)
private def box27924_12_gram12_run32 : Option (Grid 12) := box27924_12_gram12_run32Rows.map Grid.ofRows
private theorem box27924_12_gram12_run32_eq : (box27924_12_gram12_run0.bind (run row27924Orientation.signs 32 0xa265a25465b3a5626352a28154714251a5415287a18465b3857382738172a162635261527132a2815471854153212130321061a85287a18465b38573827365b281727132854186215321213063206120)) = box27924_12_gram12_run32 := by decide +kernel

private def box27924_12_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram12_run32.bind (run row27924Orientation.signs 8 0xa265a25465b3a5626352a28154714251))).map Grid.toRows)
private def box27924_12_gram12_run64 : Option (Grid 12) := box27924_12_gram12_run64Rows.map Grid.ofRows
private theorem box27924_12_gram12_run64_eq : (box27924_12_gram12_run32.bind (run row27924Orientation.signs 8 0xa265a25465b3a5626352a28154714251)) = box27924_12_gram12_run64 := by decide +kernel

private theorem box27924_12_gram12_run : box27924_12_gram4_right.bind (run row27924Orientation.signs 72 0xa265a25465b3a5626352a28154714251a5415287a18465b3857382738172a162635261527132a2815471854153212130321061a85287a18465b38573827365b2817271328541862153212130632061203210528785738273b25386728172635261526052853254715321213032108273527350737132532121303210527353212130321076b997832173b75332717031) = box27924_12_gram12_run64 :=
  run_from_eq row27924Orientation.signs 32 40 0xa265a25465b3a5626352a28154714251a5415287a18465b3857382738172a162635261527132a2815471854153212130321061a85287a18465b38573827365b2817271328541862153212130632061203210528785738273b25386728172635261526052853254715321213032108273527350737132532121303210527353212130321076b997832173b75332717031 box27924_12_gram12_run0_eq (run_from_eq row27924Orientation.signs 32 8 0xa265a25465b3a5626352a28154714251a5415287a18465b3857382738172a162635261527132a2815471854153212130321061a85287a18465b38573827365b281727132854186215321213063206120 box27924_12_gram12_run32_eq (box27924_12_gram12_run64_eq))

def box27924_12_gram12 : Tree 12 := .close 72 0xa265a25465b3a5626352a28154714251a5415287a18465b3857382738172a162635261527132a2815471854153212130321061a85287a18465b38573827365b2817271328541862153212130632061203210528785738273b25386728172635261526052853254715321213032108273527350737132532121303210527353212130321076b997832173b75332717031
private theorem box27924_12_gram12_checked : box27924_12_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram12_run (by decide +kernel)

def box27924_12_gram4 : Tree 12 := .split 2 0x85415471 3 7 (50780144824300) box27924_12_gram5 box27924_12_gram12
private theorem box27924_12_gram4_checked : box27924_12_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram4_run box27924_12_gram4_left_eq box27924_12_gram4_right_eq box27924_12_gram5_checked box27924_12_gram12_checked

def box27924_12_gram2 : Tree 12 := .split 0 0x0 1 7 (-147308797022951) box27924_12_gram3 box27924_12_gram4
private theorem box27924_12_gram2_checked : box27924_12_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram2_run box27924_12_gram2_left_eq box27924_12_gram2_right_eq box27924_12_gram3_checked box27924_12_gram4_checked

private def box27924_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram1_right.bind (run row27924Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27924_12_gram13_run0 : Option (Grid 12) := box27924_12_gram13_run0Rows.map Grid.ofRows
private theorem box27924_12_gram13_run0_eq : (box27924_12_gram1_right.bind (run row27924Orientation.signs 1 0x3271)) = box27924_12_gram13_run0 := by decide +kernel

private theorem box27924_12_gram13_run : box27924_12_gram1_right.bind (run row27924Orientation.signs 1 0x3271) = box27924_12_gram13_run0 :=
  box27924_12_gram13_run0_eq

def box27924_12_gram13 : Tree 12 := .close 1 0x3271
private theorem box27924_12_gram13_checked : box27924_12_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram13_run (by decide +kernel)

def box27924_12_gram1 : Tree 12 := .split 12 0x321092832130321021303210502121303210213082713271 3 7 (74972128164143) box27924_12_gram2 box27924_12_gram13
theorem box27924_12_gram1_checked : box27924_12_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram1_run box27924_12_gram1_left_eq box27924_12_gram1_right_eq box27924_12_gram2_checked box27924_12_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
