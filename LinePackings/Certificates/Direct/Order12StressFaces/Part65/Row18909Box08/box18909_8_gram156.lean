module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

/-! # Gram checks for row 18909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_8_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram155_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_8_gram156_run0 : Option (Grid 12) := box18909_8_gram156_run0Rows.map Grid.ofRows
private theorem box18909_8_gram156_run0_eq : (box18909_8_gram155_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_8_gram156_run0 := by decide +kernel

private theorem box18909_8_gram156_run : box18909_8_gram155_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_8_gram156_run0 :=
  box18909_8_gram156_run0_eq

private def box18909_8_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram156_run0 0 0 1 9 (52557062044436) false).map Grid.toRows)
private def box18909_8_gram156_left : Option (Grid 12) := box18909_8_gram156_leftRows.map Grid.ofRows
private theorem box18909_8_gram156_left_eq : splitChild? row18909Orientation.signs box18909_8_gram156_run0 0 0 1 9 (52557062044436) false = box18909_8_gram156_left := by decide +kernel

private def box18909_8_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram156_run0 0 0 1 9 (52557062044436) true).map Grid.toRows)
private def box18909_8_gram156_right : Option (Grid 12) := box18909_8_gram156_rightRows.map Grid.ofRows
private theorem box18909_8_gram156_right_eq : splitChild? row18909Orientation.signs box18909_8_gram156_run0 0 0 1 9 (52557062044436) true = box18909_8_gram156_right := by decide +kernel

private def box18909_8_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram156_left.bind (run row18909Orientation.signs 2 0x61944391))).map Grid.toRows)
private def box18909_8_gram157_run0 : Option (Grid 12) := box18909_8_gram157_run0Rows.map Grid.ofRows
private theorem box18909_8_gram157_run0_eq : (box18909_8_gram156_left.bind (run row18909Orientation.signs 2 0x61944391)) = box18909_8_gram157_run0 := by decide +kernel

private theorem box18909_8_gram157_run : box18909_8_gram156_left.bind (run row18909Orientation.signs 2 0x61944391) = box18909_8_gram157_run0 :=
  box18909_8_gram157_run0_eq

private def box18909_8_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram157_run0 0 0 3 9 (-91561698861648) false).map Grid.toRows)
private def box18909_8_gram157_left : Option (Grid 12) := box18909_8_gram157_leftRows.map Grid.ofRows
private theorem box18909_8_gram157_left_eq : splitChild? row18909Orientation.signs box18909_8_gram157_run0 0 0 3 9 (-91561698861648) false = box18909_8_gram157_left := by decide +kernel

private def box18909_8_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram157_run0 0 0 3 9 (-91561698861648) true).map Grid.toRows)
private def box18909_8_gram157_right : Option (Grid 12) := box18909_8_gram157_rightRows.map Grid.ofRows
private theorem box18909_8_gram157_right_eq : splitChild? row18909Orientation.signs box18909_8_gram157_run0 0 0 3 9 (-91561698861648) true = box18909_8_gram157_right := by decide +kernel

private def box18909_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram157_left.bind (run row18909Orientation.signs 16 0xa97192a5a195a291a9719251a195a971a195a971a19563906397719343919031))).map Grid.toRows)
private def box18909_8_gram158_run0 : Option (Grid 12) := box18909_8_gram158_run0Rows.map Grid.ofRows
private theorem box18909_8_gram158_run0_eq : (box18909_8_gram157_left.bind (run row18909Orientation.signs 16 0xa97192a5a195a291a9719251a195a971a195a971a19563906397719343919031)) = box18909_8_gram158_run0 := by decide +kernel

private theorem box18909_8_gram158_run : box18909_8_gram157_left.bind (run row18909Orientation.signs 16 0xa97192a5a195a291a9719251a195a971a195a971a19563906397719343919031) = box18909_8_gram158_run0 :=
  box18909_8_gram158_run0_eq

private def box18909_8_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram158_run0 0 0 5 9 (78441528684424) false).map Grid.toRows)
private def box18909_8_gram158_left : Option (Grid 12) := box18909_8_gram158_leftRows.map Grid.ofRows
private theorem box18909_8_gram158_left_eq : splitChild? row18909Orientation.signs box18909_8_gram158_run0 0 0 5 9 (78441528684424) false = box18909_8_gram158_left := by decide +kernel

private def box18909_8_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram158_run0 0 0 5 9 (78441528684424) true).map Grid.toRows)
private def box18909_8_gram158_right : Option (Grid 12) := box18909_8_gram158_rightRows.map Grid.ofRows
private theorem box18909_8_gram158_right_eq : splitChild? row18909Orientation.signs box18909_8_gram158_run0 0 0 5 9 (78441528684424) true = box18909_8_gram158_right := by decide +kernel

private def box18909_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram158_left.bind (run row18909Orientation.signs 24 0x53976395a1956195653275a1a971213032105397a19521957593854192a5814375a1a291a9716395a195615265325491))).map Grid.toRows)
private def box18909_8_gram159_run0 : Option (Grid 12) := box18909_8_gram159_run0Rows.map Grid.ofRows
private theorem box18909_8_gram159_run0_eq : (box18909_8_gram158_left.bind (run row18909Orientation.signs 24 0x53976395a1956195653275a1a971213032105397a19521957593854192a5814375a1a291a9716395a195615265325491)) = box18909_8_gram159_run0 := by decide +kernel

private theorem box18909_8_gram159_run : box18909_8_gram158_left.bind (run row18909Orientation.signs 24 0x53976395a1956195653275a1a971213032105397a19521957593854192a5814375a1a291a9716395a195615265325491) = box18909_8_gram159_run0 :=
  box18909_8_gram159_run0_eq

private def box18909_8_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram159_run0 0 0 1 9 (37394048221264) false).map Grid.toRows)
private def box18909_8_gram159_left : Option (Grid 12) := box18909_8_gram159_leftRows.map Grid.ofRows
private theorem box18909_8_gram159_left_eq : splitChild? row18909Orientation.signs box18909_8_gram159_run0 0 0 1 9 (37394048221264) false = box18909_8_gram159_left := by decide +kernel

private def box18909_8_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram159_run0 0 0 1 9 (37394048221264) true).map Grid.toRows)
private def box18909_8_gram159_right : Option (Grid 12) := box18909_8_gram159_rightRows.map Grid.ofRows
private theorem box18909_8_gram159_right_eq : splitChild? row18909Orientation.signs box18909_8_gram159_run0 0 0 1 9 (37394048221264) true = box18909_8_gram159_right := by decide +kernel

private def box18909_8_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram159_left.bind (run row18909Orientation.signs 32 0xa6b8a8b686536532a691a971a9518541a831321086baa397a8b66395a1956195719386532153854381436532a891a69185915491a39153914391a971a951983121303210))).map Grid.toRows)
private def box18909_8_gram160_run0 : Option (Grid 12) := box18909_8_gram160_run0Rows.map Grid.ofRows
private theorem box18909_8_gram160_run0_eq : (box18909_8_gram159_left.bind (run row18909Orientation.signs 32 0xa6b8a8b686536532a691a971a9518541a831321086baa397a8b66395a1956195719386532153854381436532a891a69185915491a39153914391a971a951983121303210)) = box18909_8_gram160_run0 := by decide +kernel

private def box18909_8_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram160_run0.bind (run row18909Orientation.signs 2 0xa6b8a8b6))).map Grid.toRows)
private def box18909_8_gram160_run32 : Option (Grid 12) := box18909_8_gram160_run32Rows.map Grid.ofRows
private theorem box18909_8_gram160_run32_eq : (box18909_8_gram160_run0.bind (run row18909Orientation.signs 2 0xa6b8a8b6)) = box18909_8_gram160_run32 := by decide +kernel

private theorem box18909_8_gram160_run : box18909_8_gram159_left.bind (run row18909Orientation.signs 34 0xa6b8a8b686536532a691a971a9518541a831321086baa397a8b66395a1956195719386532153854381436532a891a69185915491a39153914391a971a951983121303210) = box18909_8_gram160_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0xa6b8a8b686536532a691a971a9518541a831321086baa397a8b66395a1956195719386532153854381436532a891a69185915491a39153914391a971a951983121303210 box18909_8_gram160_run0_eq (box18909_8_gram160_run32_eq)

def box18909_8_gram160 : Tree 12 := .close 34 0xa6b8a8b686536532a691a971a9518541a831321086baa397a8b66395a1956195719386532153854381436532a891a69185915491a39153914391a971a951983121303210
private theorem box18909_8_gram160_checked : box18909_8_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram159_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram160_run (by decide +kernel)

private def box18909_8_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram159_right.bind (run row18909Orientation.signs 5 0x31202196619464535491))).map Grid.toRows)
private def box18909_8_gram161_run0 : Option (Grid 12) := box18909_8_gram161_run0Rows.map Grid.ofRows
private theorem box18909_8_gram161_run0_eq : (box18909_8_gram159_right.bind (run row18909Orientation.signs 5 0x31202196619464535491)) = box18909_8_gram161_run0 := by decide +kernel

private theorem box18909_8_gram161_run : box18909_8_gram159_right.bind (run row18909Orientation.signs 5 0x31202196619464535491) = box18909_8_gram161_run0 :=
  box18909_8_gram161_run0_eq

def box18909_8_gram161 : Tree 12 := .close 5 0x31202196619464535491
private theorem box18909_8_gram161_checked : box18909_8_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram159_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram161_run (by decide +kernel)

def box18909_8_gram159 : Tree 12 := .split 24 0x53976395a1956195653275a1a971213032105397a19521957593854192a5814375a1a291a9716395a195615265325491 1 9 (37394048221264) box18909_8_gram160 box18909_8_gram161
private theorem box18909_8_gram159_checked : box18909_8_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram158_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram159_run box18909_8_gram159_left_eq box18909_8_gram159_right_eq box18909_8_gram160_checked box18909_8_gram161_checked

private def box18909_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram158_right.bind (run row18909Orientation.signs 32 0x90869865608498a390638653854360a263726532643243a172a142a140a1a691769163918541a931a431a031a42161a021a0321086ba63bab3a8a3975397429692a591a5a195219561947193a253814360a264726052643275a164a143a172a1a691769174915491a391a971a951a8314231a0315031a84021303210a3975397429692a591a5a4956395a19521957593729381436152a052653275a143a172a16491a391a291a971a951a45121303210a39792a5a4956395a19561952195615265325491a291a9519251))).map Grid.toRows)
private def box18909_8_gram162_run0 : Option (Grid 12) := box18909_8_gram162_run0Rows.map Grid.ofRows
private theorem box18909_8_gram162_run0_eq : (box18909_8_gram158_right.bind (run row18909Orientation.signs 32 0x90869865608498a390638653854360a263726532643243a172a142a140a1a691769163918541a931a431a031a42161a021a0321086ba63bab3a8a3975397429692a591a5a195219561947193a253814360a264726052643275a164a143a172a1a691769174915491a391a971a951a8314231a0315031a84021303210a3975397429692a591a5a4956395a19521957593729381436152a052653275a143a172a16491a391a291a971a951a45121303210a39792a5a4956395a19561952195615265325491a291a9519251)) = box18909_8_gram162_run0 := by decide +kernel

private def box18909_8_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram162_run0.bind (run row18909Orientation.signs 32 0x90869865608498a390638653854360a263726532643243a172a142a140a1a691769163918541a931a431a031a42161a021a0321086ba63bab3a8a3975397429692a591a5a195219561947193a253814360a264726052643275a164a143a172a1a691769174915491a391a971a951a8314231a0315031a84021303210a3975397429692a591a5a4956395))).map Grid.toRows)
private def box18909_8_gram162_run32 : Option (Grid 12) := box18909_8_gram162_run32Rows.map Grid.ofRows
private theorem box18909_8_gram162_run32_eq : (box18909_8_gram162_run0.bind (run row18909Orientation.signs 32 0x90869865608498a390638653854360a263726532643243a172a142a140a1a691769163918541a931a431a031a42161a021a0321086ba63bab3a8a3975397429692a591a5a195219561947193a253814360a264726052643275a164a143a172a1a691769174915491a391a971a951a8314231a0315031a84021303210a3975397429692a591a5a4956395)) = box18909_8_gram162_run32 := by decide +kernel

private def box18909_8_gram162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram162_run32.bind (run row18909Orientation.signs 32 0x90869865608498a390638653854360a263726532643243a172a142a140a1a691769163918541a931a431a031a42161a021a0321086ba63bab3a8a3975397429692a591a5a19521956194))).map Grid.toRows)
private def box18909_8_gram162_run64 : Option (Grid 12) := box18909_8_gram162_run64Rows.map Grid.ofRows
private theorem box18909_8_gram162_run64_eq : (box18909_8_gram162_run32.bind (run row18909Orientation.signs 32 0x90869865608498a390638653854360a263726532643243a172a142a140a1a691769163918541a931a431a031a42161a021a0321086ba63bab3a8a3975397429692a591a5a19521956194)) = box18909_8_gram162_run64 := by decide +kernel

private def box18909_8_gram162_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram162_run64.bind (run row18909Orientation.signs 5 0x90869865608498a39063))).map Grid.toRows)
private def box18909_8_gram162_run96 : Option (Grid 12) := box18909_8_gram162_run96Rows.map Grid.ofRows
private theorem box18909_8_gram162_run96_eq : (box18909_8_gram162_run64.bind (run row18909Orientation.signs 5 0x90869865608498a39063)) = box18909_8_gram162_run96 := by decide +kernel

private theorem box18909_8_gram162_run : box18909_8_gram158_right.bind (run row18909Orientation.signs 101 0x90869865608498a390638653854360a263726532643243a172a142a140a1a691769163918541a931a431a031a42161a021a0321086ba63bab3a8a3975397429692a591a5a195219561947193a253814360a264726052643275a164a143a172a1a691769174915491a391a971a951a8314231a0315031a84021303210a3975397429692a591a5a4956395a19521957593729381436152a052653275a143a172a16491a391a291a971a951a45121303210a39792a5a4956395a19561952195615265325491a291a9519251) = box18909_8_gram162_run96 :=
  run_from_eq row18909Orientation.signs 32 69 0x90869865608498a390638653854360a263726532643243a172a142a140a1a691769163918541a931a431a031a42161a021a0321086ba63bab3a8a3975397429692a591a5a195219561947193a253814360a264726052643275a164a143a172a1a691769174915491a391a971a951a8314231a0315031a84021303210a3975397429692a591a5a4956395a19521957593729381436152a052653275a143a172a16491a391a291a971a951a45121303210a39792a5a4956395a19561952195615265325491a291a9519251 box18909_8_gram162_run0_eq (run_from_eq row18909Orientation.signs 32 37 0x90869865608498a390638653854360a263726532643243a172a142a140a1a691769163918541a931a431a031a42161a021a0321086ba63bab3a8a3975397429692a591a5a195219561947193a253814360a264726052643275a164a143a172a1a691769174915491a391a971a951a8314231a0315031a84021303210a3975397429692a591a5a4956395 box18909_8_gram162_run32_eq (run_from_eq row18909Orientation.signs 32 5 0x90869865608498a390638653854360a263726532643243a172a142a140a1a691769163918541a931a431a031a42161a021a0321086ba63bab3a8a3975397429692a591a5a19521956194 box18909_8_gram162_run64_eq (box18909_8_gram162_run96_eq)))

def box18909_8_gram162 : Tree 12 := .close 101 0x90869865608498a390638653854360a263726532643243a172a142a140a1a691769163918541a931a431a031a42161a021a0321086ba63bab3a8a3975397429692a591a5a195219561947193a253814360a264726052643275a164a143a172a1a691769174915491a391a971a951a8314231a0315031a84021303210a3975397429692a591a5a4956395a19521957593729381436152a052653275a143a172a16491a391a291a971a951a45121303210a39792a5a4956395a19561952195615265325491a291a9519251
private theorem box18909_8_gram162_checked : box18909_8_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram158_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram162_run (by decide +kernel)

def box18909_8_gram158 : Tree 12 := .split 16 0xa97192a5a195a291a9719251a195a971a195a971a19563906397719343919031 5 9 (78441528684424) box18909_8_gram159 box18909_8_gram162
private theorem box18909_8_gram158_checked : box18909_8_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram157_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram158_run box18909_8_gram158_left_eq box18909_8_gram158_right_eq box18909_8_gram159_checked box18909_8_gram162_checked

private def box18909_8_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram157_right.bind (run row18909Orientation.signs 24 0x649321936392925192312130321021936152653292519231213032102193925163902130321065932153539190316390))).map Grid.toRows)
private def box18909_8_gram163_run0 : Option (Grid 12) := box18909_8_gram163_run0Rows.map Grid.ofRows
private theorem box18909_8_gram163_run0_eq : (box18909_8_gram157_right.bind (run row18909Orientation.signs 24 0x649321936392925192312130321021936152653292519231213032102193925163902130321065932153539190316390)) = box18909_8_gram163_run0 := by decide +kernel

private theorem box18909_8_gram163_run : box18909_8_gram157_right.bind (run row18909Orientation.signs 24 0x649321936392925192312130321021936152653292519231213032102193925163902130321065932153539190316390) = box18909_8_gram163_run0 :=
  box18909_8_gram163_run0_eq

private def box18909_8_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram163_run0 0 0 5 9 (78441528684424) false).map Grid.toRows)
private def box18909_8_gram163_left : Option (Grid 12) := box18909_8_gram163_leftRows.map Grid.ofRows
private theorem box18909_8_gram163_left_eq : splitChild? row18909Orientation.signs box18909_8_gram163_run0 0 0 5 9 (78441528684424) false = box18909_8_gram163_left := by decide +kernel

private def box18909_8_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram163_run0 0 0 5 9 (78441528684424) true).map Grid.toRows)
private def box18909_8_gram163_right : Option (Grid 12) := box18909_8_gram163_rightRows.map Grid.ofRows
private theorem box18909_8_gram163_right_eq : splitChild? row18909Orientation.signs box18909_8_gram163_run0 0 0 5 9 (78441528684424) true = box18909_8_gram163_right := by decide +kernel

private theorem box18909_8_gram164_run : box18909_8_gram163_left.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram163_left :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram163_left

private def box18909_8_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram163_left 0 0 1 9 (37394048221264) false).map Grid.toRows)
private def box18909_8_gram164_left : Option (Grid 12) := box18909_8_gram164_leftRows.map Grid.ofRows
private theorem box18909_8_gram164_left_eq : splitChild? row18909Orientation.signs box18909_8_gram163_left 0 0 1 9 (37394048221264) false = box18909_8_gram164_left := by decide +kernel

private def box18909_8_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram163_left 0 0 1 9 (37394048221264) true).map Grid.toRows)
private def box18909_8_gram164_right : Option (Grid 12) := box18909_8_gram164_rightRows.map Grid.ofRows
private theorem box18909_8_gram164_right_eq : splitChild? row18909Orientation.signs box18909_8_gram163_left 0 0 1 9 (37394048221264) true = box18909_8_gram164_right := by decide +kernel

private def box18909_8_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram164_left.bind (run row18909Orientation.signs 6 0x915292312130321021959231))).map Grid.toRows)
private def box18909_8_gram165_run0 : Option (Grid 12) := box18909_8_gram165_run0Rows.map Grid.ofRows
private theorem box18909_8_gram165_run0_eq : (box18909_8_gram164_left.bind (run row18909Orientation.signs 6 0x915292312130321021959231)) = box18909_8_gram165_run0 := by decide +kernel

private theorem box18909_8_gram165_run : box18909_8_gram164_left.bind (run row18909Orientation.signs 6 0x915292312130321021959231) = box18909_8_gram165_run0 :=
  box18909_8_gram165_run0_eq

def box18909_8_gram165 : Tree 12 := .close 6 0x915292312130321021959231
private theorem box18909_8_gram165_checked : box18909_8_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram164_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram165_run (by decide +kernel)

private def box18909_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram164_right.bind (run row18909Orientation.signs 8 0x21966194645392536192653254915391))).map Grid.toRows)
private def box18909_8_gram166_run0 : Option (Grid 12) := box18909_8_gram166_run0Rows.map Grid.ofRows
private theorem box18909_8_gram166_run0_eq : (box18909_8_gram164_right.bind (run row18909Orientation.signs 8 0x21966194645392536192653254915391)) = box18909_8_gram166_run0 := by decide +kernel

private theorem box18909_8_gram166_run : box18909_8_gram164_right.bind (run row18909Orientation.signs 8 0x21966194645392536192653254915391) = box18909_8_gram166_run0 :=
  box18909_8_gram166_run0_eq

def box18909_8_gram166 : Tree 12 := .close 8 0x21966194645392536192653254915391
private theorem box18909_8_gram166_checked : box18909_8_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram164_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram166_run (by decide +kernel)

def box18909_8_gram164 : Tree 12 := .split 0 0x0 1 9 (37394048221264) box18909_8_gram165 box18909_8_gram166
private theorem box18909_8_gram164_checked : box18909_8_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram163_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram164_run box18909_8_gram164_left_eq box18909_8_gram164_right_eq box18909_8_gram165_checked box18909_8_gram166_checked

private def box18909_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram163_right.bind (run row18909Orientation.signs 16 0x2196619461926432913292519231423143212130321042962193925121303210))).map Grid.toRows)
private def box18909_8_gram167_run0 : Option (Grid 12) := box18909_8_gram167_run0Rows.map Grid.ofRows
private theorem box18909_8_gram167_run0_eq : (box18909_8_gram163_right.bind (run row18909Orientation.signs 16 0x2196619461926432913292519231423143212130321042962193925121303210)) = box18909_8_gram167_run0 := by decide +kernel

private theorem box18909_8_gram167_run : box18909_8_gram163_right.bind (run row18909Orientation.signs 16 0x2196619461926432913292519231423143212130321042962193925121303210) = box18909_8_gram167_run0 :=
  box18909_8_gram167_run0_eq

def box18909_8_gram167 : Tree 12 := .close 16 0x2196619461926432913292519231423143212130321042962193925121303210
private theorem box18909_8_gram167_checked : box18909_8_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram163_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram167_run (by decide +kernel)

def box18909_8_gram163 : Tree 12 := .split 24 0x649321936392925192312130321021936152653292519231213032102193925163902130321065932153539190316390 5 9 (78441528684424) box18909_8_gram164 box18909_8_gram167
private theorem box18909_8_gram163_checked : box18909_8_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram157_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram163_run box18909_8_gram163_left_eq box18909_8_gram163_right_eq box18909_8_gram164_checked box18909_8_gram167_checked

def box18909_8_gram157 : Tree 12 := .split 2 0x61944391 3 9 (-91561698861648) box18909_8_gram158 box18909_8_gram163
private theorem box18909_8_gram157_checked : box18909_8_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram156_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram157_run box18909_8_gram157_left_eq box18909_8_gram157_right_eq box18909_8_gram158_checked box18909_8_gram163_checked

private def box18909_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram156_right.bind (run row18909Orientation.signs 3 0x549143919051))).map Grid.toRows)
private def box18909_8_gram168_run0 : Option (Grid 12) := box18909_8_gram168_run0Rows.map Grid.ofRows
private theorem box18909_8_gram168_run0_eq : (box18909_8_gram156_right.bind (run row18909Orientation.signs 3 0x549143919051)) = box18909_8_gram168_run0 := by decide +kernel

private theorem box18909_8_gram168_run : box18909_8_gram156_right.bind (run row18909Orientation.signs 3 0x549143919051) = box18909_8_gram168_run0 :=
  box18909_8_gram168_run0_eq

private def box18909_8_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram168_run0 0 0 3 9 (-91561698861648) false).map Grid.toRows)
private def box18909_8_gram168_left : Option (Grid 12) := box18909_8_gram168_leftRows.map Grid.ofRows
private theorem box18909_8_gram168_left_eq : splitChild? row18909Orientation.signs box18909_8_gram168_run0 0 0 3 9 (-91561698861648) false = box18909_8_gram168_left := by decide +kernel

private def box18909_8_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram168_run0 0 0 3 9 (-91561698861648) true).map Grid.toRows)
private def box18909_8_gram168_right : Option (Grid 12) := box18909_8_gram168_rightRows.map Grid.ofRows
private theorem box18909_8_gram168_right_eq : splitChild? row18909Orientation.signs box18909_8_gram168_run0 0 0 3 9 (-91561698861648) true = box18909_8_gram168_right := by decide +kernel

private def box18909_8_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram168_left.bind (run row18909Orientation.signs 29 0x60526591603163215021213032102196639561956194926364536532639132102196639561956194645365326395615265326390639792534391))).map Grid.toRows)
private def box18909_8_gram169_run0 : Option (Grid 12) := box18909_8_gram169_run0Rows.map Grid.ofRows
private theorem box18909_8_gram169_run0_eq : (box18909_8_gram168_left.bind (run row18909Orientation.signs 29 0x60526591603163215021213032102196639561956194926364536532639132102196639561956194645365326395615265326390639792534391)) = box18909_8_gram169_run0 := by decide +kernel

private theorem box18909_8_gram169_run : box18909_8_gram168_left.bind (run row18909Orientation.signs 29 0x60526591603163215021213032102196639561956194926364536532639132102196639561956194645365326395615265326390639792534391) = box18909_8_gram169_run0 :=
  box18909_8_gram169_run0_eq

def box18909_8_gram169 : Tree 12 := .close 29 0x60526591603163215021213032102196639561956194926364536532639132102196639561956194645365326395615265326390639792534391
private theorem box18909_8_gram169_checked : box18909_8_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram168_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram169_run (by decide +kernel)

private def box18909_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram168_right.bind (run row18909Orientation.signs 2 0x71936390))).map Grid.toRows)
private def box18909_8_gram170_run0 : Option (Grid 12) := box18909_8_gram170_run0Rows.map Grid.ofRows
private theorem box18909_8_gram170_run0_eq : (box18909_8_gram168_right.bind (run row18909Orientation.signs 2 0x71936390)) = box18909_8_gram170_run0 := by decide +kernel

private theorem box18909_8_gram170_run : box18909_8_gram168_right.bind (run row18909Orientation.signs 2 0x71936390) = box18909_8_gram170_run0 :=
  box18909_8_gram170_run0_eq

private def box18909_8_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram170_run0 0 0 5 9 (78441528684424) false).map Grid.toRows)
private def box18909_8_gram170_left : Option (Grid 12) := box18909_8_gram170_leftRows.map Grid.ofRows
private theorem box18909_8_gram170_left_eq : splitChild? row18909Orientation.signs box18909_8_gram170_run0 0 0 5 9 (78441528684424) false = box18909_8_gram170_left := by decide +kernel

private def box18909_8_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram170_run0 0 0 5 9 (78441528684424) true).map Grid.toRows)
private def box18909_8_gram170_right : Option (Grid 12) := box18909_8_gram170_rightRows.map Grid.ofRows
private theorem box18909_8_gram170_right_eq : splitChild? row18909Orientation.signs box18909_8_gram170_run0 0 0 5 9 (78441528684424) true = box18909_8_gram170_right := by decide +kernel

private def box18909_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram170_left.bind (run row18909Orientation.signs 32 0x96329261632121303210219661956194645392536532639121303210219663956194645361526532639163956194645365326391639561946453653263916194645363956532659363904395925354919051))).map Grid.toRows)
private def box18909_8_gram171_run0 : Option (Grid 12) := box18909_8_gram171_run0Rows.map Grid.ofRows
private theorem box18909_8_gram171_run0_eq : (box18909_8_gram170_left.bind (run row18909Orientation.signs 32 0x96329261632121303210219661956194645392536532639121303210219663956194645361526532639163956194645365326391639561946453653263916194645363956532659363904395925354919051)) = box18909_8_gram171_run0 := by decide +kernel

private def box18909_8_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram171_run0.bind (run row18909Orientation.signs 9 0x963292616321213032102196619561946453))).map Grid.toRows)
private def box18909_8_gram171_run32 : Option (Grid 12) := box18909_8_gram171_run32Rows.map Grid.ofRows
private theorem box18909_8_gram171_run32_eq : (box18909_8_gram171_run0.bind (run row18909Orientation.signs 9 0x963292616321213032102196619561946453)) = box18909_8_gram171_run32 := by decide +kernel

private theorem box18909_8_gram171_run : box18909_8_gram170_left.bind (run row18909Orientation.signs 41 0x96329261632121303210219661956194645392536532639121303210219663956194645361526532639163956194645365326391639561946453653263916194645363956532659363904395925354919051) = box18909_8_gram171_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x96329261632121303210219661956194645392536532639121303210219663956194645361526532639163956194645365326391639561946453653263916194645363956532659363904395925354919051 box18909_8_gram171_run0_eq (box18909_8_gram171_run32_eq)

def box18909_8_gram171 : Tree 12 := .close 41 0x96329261632121303210219661956194645392536532639121303210219663956194645361526532639163956194645365326391639561946453653263916194645363956532659363904395925354919051
private theorem box18909_8_gram171_checked : box18909_8_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram170_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram171_run (by decide +kernel)

private def box18909_8_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram170_right.bind (run row18909Orientation.signs 16 0x76a1a19575a1a971a195a971a19561526532a971639063954395a19565939051))).map Grid.toRows)
private def box18909_8_gram172_run0 : Option (Grid 12) := box18909_8_gram172_run0Rows.map Grid.ofRows
private theorem box18909_8_gram172_run0_eq : (box18909_8_gram170_right.bind (run row18909Orientation.signs 16 0x76a1a19575a1a971a195a971a19561526532a971639063954395a19565939051)) = box18909_8_gram172_run0 := by decide +kernel

private theorem box18909_8_gram172_run : box18909_8_gram170_right.bind (run row18909Orientation.signs 16 0x76a1a19575a1a971a195a971a19561526532a971639063954395a19565939051) = box18909_8_gram172_run0 :=
  box18909_8_gram172_run0_eq

private def box18909_8_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram172_run0 0 0 1 9 (67720075867608) false).map Grid.toRows)
private def box18909_8_gram172_left : Option (Grid 12) := box18909_8_gram172_leftRows.map Grid.ofRows
private theorem box18909_8_gram172_left_eq : splitChild? row18909Orientation.signs box18909_8_gram172_run0 0 0 1 9 (67720075867608) false = box18909_8_gram172_left := by decide +kernel

private def box18909_8_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram172_run0 0 0 1 9 (67720075867608) true).map Grid.toRows)
private def box18909_8_gram172_right : Option (Grid 12) := box18909_8_gram172_rightRows.map Grid.ofRows
private theorem box18909_8_gram172_right_eq : splitChild? row18909Orientation.signs box18909_8_gram172_run0 0 0 1 9 (67720075867608) true = box18909_8_gram172_right := by decide +kernel

private def box18909_8_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram172_left.bind (run row18909Orientation.signs 32 0x3120219692a561946472617272a17691a2917291a971647192514231429692a5a1956475619475937193645321536152653272a176917491549153914391a971a251))).map Grid.toRows)
private def box18909_8_gram173_run0 : Option (Grid 12) := box18909_8_gram173_run0Rows.map Grid.ofRows
private theorem box18909_8_gram173_run0_eq : (box18909_8_gram172_left.bind (run row18909Orientation.signs 32 0x3120219692a561946472617272a17691a2917291a971647192514231429692a5a1956475619475937193645321536152653272a176917491549153914391a971a251)) = box18909_8_gram173_run0 := by decide +kernel

private def box18909_8_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram173_run0.bind (run row18909Orientation.signs 1 0x3120))).map Grid.toRows)
private def box18909_8_gram173_run32 : Option (Grid 12) := box18909_8_gram173_run32Rows.map Grid.ofRows
private theorem box18909_8_gram173_run32_eq : (box18909_8_gram173_run0.bind (run row18909Orientation.signs 1 0x3120)) = box18909_8_gram173_run32 := by decide +kernel

private theorem box18909_8_gram173_run : box18909_8_gram172_left.bind (run row18909Orientation.signs 33 0x3120219692a561946472617272a17691a2917291a971647192514231429692a5a1956475619475937193645321536152653272a176917491549153914391a971a251) = box18909_8_gram173_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x3120219692a561946472617272a17691a2917291a971647192514231429692a5a1956475619475937193645321536152653272a176917491549153914391a971a251 box18909_8_gram173_run0_eq (box18909_8_gram173_run32_eq)

def box18909_8_gram173 : Tree 12 := .close 33 0x3120219692a561946472617272a17691a2917291a971647192514231429692a5a1956475619475937193645321536152653272a176917491549153914391a971a251
private theorem box18909_8_gram173_checked : box18909_8_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram172_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram173_run (by decide +kernel)

private def box18909_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram172_right.bind (run row18909Orientation.signs 17 0x92619251213032102196619561946453925365326391639061946453549143919051))).map Grid.toRows)
private def box18909_8_gram174_run0 : Option (Grid 12) := box18909_8_gram174_run0Rows.map Grid.ofRows
private theorem box18909_8_gram174_run0_eq : (box18909_8_gram172_right.bind (run row18909Orientation.signs 17 0x92619251213032102196619561946453925365326391639061946453549143919051)) = box18909_8_gram174_run0 := by decide +kernel

private theorem box18909_8_gram174_run : box18909_8_gram172_right.bind (run row18909Orientation.signs 17 0x92619251213032102196619561946453925365326391639061946453549143919051) = box18909_8_gram174_run0 :=
  box18909_8_gram174_run0_eq

def box18909_8_gram174 : Tree 12 := .close 17 0x92619251213032102196619561946453925365326391639061946453549143919051
private theorem box18909_8_gram174_checked : box18909_8_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram172_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram174_run (by decide +kernel)

def box18909_8_gram172 : Tree 12 := .split 16 0x76a1a19575a1a971a195a971a19561526532a971639063954395a19565939051 1 9 (67720075867608) box18909_8_gram173 box18909_8_gram174
private theorem box18909_8_gram172_checked : box18909_8_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram170_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram172_run box18909_8_gram172_left_eq box18909_8_gram172_right_eq box18909_8_gram173_checked box18909_8_gram174_checked

def box18909_8_gram170 : Tree 12 := .split 2 0x71936390 5 9 (78441528684424) box18909_8_gram171 box18909_8_gram172
private theorem box18909_8_gram170_checked : box18909_8_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram168_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram170_run box18909_8_gram170_left_eq box18909_8_gram170_right_eq box18909_8_gram171_checked box18909_8_gram172_checked

def box18909_8_gram168 : Tree 12 := .split 3 0x549143919051 3 9 (-91561698861648) box18909_8_gram169 box18909_8_gram170
private theorem box18909_8_gram168_checked : box18909_8_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram156_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram168_run box18909_8_gram168_left_eq box18909_8_gram168_right_eq box18909_8_gram169_checked box18909_8_gram170_checked

def box18909_8_gram156 : Tree 12 := .split 1 0x9051 1 9 (52557062044436) box18909_8_gram157 box18909_8_gram168
theorem box18909_8_gram156_checked : box18909_8_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram155_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram156_run box18909_8_gram156_left_eq box18909_8_gram156_right_eq box18909_8_gram157_checked box18909_8_gram168_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
