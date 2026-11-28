module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

/-! # Gram checks for row 18909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram149_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_7_gram150_run0 : Option (Grid 12) := box18909_7_gram150_run0Rows.map Grid.ofRows
private theorem box18909_7_gram150_run0_eq : (box18909_7_gram149_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_7_gram150_run0 := by decide +kernel

private theorem box18909_7_gram150_run : box18909_7_gram149_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_7_gram150_run0 :=
  box18909_7_gram150_run0_eq

private def box18909_7_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram150_run0 0 0 1 9 (51736125059987) false).map Grid.toRows)
private def box18909_7_gram150_left : Option (Grid 12) := box18909_7_gram150_leftRows.map Grid.ofRows
private theorem box18909_7_gram150_left_eq : splitChild? row18909Orientation.signs box18909_7_gram150_run0 0 0 1 9 (51736125059987) false = box18909_7_gram150_left := by decide +kernel

private def box18909_7_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram150_run0 0 0 1 9 (51736125059987) true).map Grid.toRows)
private def box18909_7_gram150_right : Option (Grid 12) := box18909_7_gram150_rightRows.map Grid.ofRows
private theorem box18909_7_gram150_right_eq : splitChild? row18909Orientation.signs box18909_7_gram150_run0 0 0 1 9 (51736125059987) true = box18909_7_gram150_right := by decide +kernel

private def box18909_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram150_left.bind (run row18909Orientation.signs 3 0x619472539251))).map Grid.toRows)
private def box18909_7_gram151_run0 : Option (Grid 12) := box18909_7_gram151_run0Rows.map Grid.ofRows
private theorem box18909_7_gram151_run0_eq : (box18909_7_gram150_left.bind (run row18909Orientation.signs 3 0x619472539251)) = box18909_7_gram151_run0 := by decide +kernel

private theorem box18909_7_gram151_run : box18909_7_gram150_left.bind (run row18909Orientation.signs 3 0x619472539251) = box18909_7_gram151_run0 :=
  box18909_7_gram151_run0_eq

private def box18909_7_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram151_run0 0 0 3 9 (-90745389818229) false).map Grid.toRows)
private def box18909_7_gram151_left : Option (Grid 12) := box18909_7_gram151_leftRows.map Grid.ofRows
private theorem box18909_7_gram151_left_eq : splitChild? row18909Orientation.signs box18909_7_gram151_run0 0 0 3 9 (-90745389818229) false = box18909_7_gram151_left := by decide +kernel

private def box18909_7_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram151_run0 0 0 3 9 (-90745389818229) true).map Grid.toRows)
private def box18909_7_gram151_right : Option (Grid 12) := box18909_7_gram151_rightRows.map Grid.ofRows
private theorem box18909_7_gram151_right_eq : splitChild? row18909Orientation.signs box18909_7_gram151_run0 0 0 3 9 (-90745389818229) true = box18909_7_gram151_right := by decide +kernel

private def box18909_7_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram151_left.bind (run row18909Orientation.signs 16 0x92a5a291a971a19575a1a971a195a971a195a971a19563906397719343919031))).map Grid.toRows)
private def box18909_7_gram152_run0 : Option (Grid 12) := box18909_7_gram152_run0Rows.map Grid.ofRows
private theorem box18909_7_gram152_run0_eq : (box18909_7_gram151_left.bind (run row18909Orientation.signs 16 0x92a5a291a971a19575a1a971a195a971a195a971a19563906397719343919031)) = box18909_7_gram152_run0 := by decide +kernel

private theorem box18909_7_gram152_run : box18909_7_gram151_left.bind (run row18909Orientation.signs 16 0x92a5a291a971a19575a1a971a195a971a195a971a19563906397719343919031) = box18909_7_gram152_run0 :=
  box18909_7_gram152_run0_eq

private def box18909_7_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram152_run0 0 0 5 9 (76890303601881) false).map Grid.toRows)
private def box18909_7_gram152_left : Option (Grid 12) := box18909_7_gram152_leftRows.map Grid.ofRows
private theorem box18909_7_gram152_left_eq : splitChild? row18909Orientation.signs box18909_7_gram152_run0 0 0 5 9 (76890303601881) false = box18909_7_gram152_left := by decide +kernel

private def box18909_7_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram152_run0 0 0 5 9 (76890303601881) true).map Grid.toRows)
private def box18909_7_gram152_right : Option (Grid 12) := box18909_7_gram152_rightRows.map Grid.ofRows
private theorem box18909_7_gram152_right_eq : splitChild? row18909Orientation.signs box18909_7_gram152_run0 0 0 5 9 (76890303601881) true = box18909_7_gram152_right := by decide +kernel

private def box18909_7_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram152_left.bind (run row18909Orientation.signs 14 0x6395a19561956532a9715397639575a1a19575938143615265325491))).map Grid.toRows)
private def box18909_7_gram153_run0 : Option (Grid 12) := box18909_7_gram153_run0Rows.map Grid.ofRows
private theorem box18909_7_gram153_run0_eq : (box18909_7_gram152_left.bind (run row18909Orientation.signs 14 0x6395a19561956532a9715397639575a1a19575938143615265325491)) = box18909_7_gram153_run0 := by decide +kernel

private theorem box18909_7_gram153_run : box18909_7_gram152_left.bind (run row18909Orientation.signs 14 0x6395a19561956532a9715397639575a1a19575938143615265325491) = box18909_7_gram153_run0 :=
  box18909_7_gram153_run0_eq

private def box18909_7_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram153_run0 0 0 1 9 (36441363266383) false).map Grid.toRows)
private def box18909_7_gram153_left : Option (Grid 12) := box18909_7_gram153_leftRows.map Grid.ofRows
private theorem box18909_7_gram153_left_eq : splitChild? row18909Orientation.signs box18909_7_gram153_run0 0 0 1 9 (36441363266383) false = box18909_7_gram153_left := by decide +kernel

private def box18909_7_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram153_run0 0 0 1 9 (36441363266383) true).map Grid.toRows)
private def box18909_7_gram153_right : Option (Grid 12) := box18909_7_gram153_rightRows.map Grid.ofRows
private theorem box18909_7_gram153_right_eq : splitChild? row18909Orientation.signs box18909_7_gram153_run0 0 0 1 9 (36441363266383) true = box18909_7_gram153_right := by decide +kernel

private def box18909_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram153_left.bind (run row18909Orientation.signs 32 0xa8b68695986598a38653653293a1a691a391a9718541a831321086ba93a7a397a8b6a195619471938653215385438143a891a6915491a39153914391a971a95185419831))).map Grid.toRows)
private def box18909_7_gram154_run0 : Option (Grid 12) := box18909_7_gram154_run0Rows.map Grid.ofRows
private theorem box18909_7_gram154_run0_eq : (box18909_7_gram153_left.bind (run row18909Orientation.signs 32 0xa8b68695986598a38653653293a1a691a391a9718541a831321086ba93a7a397a8b6a195619471938653215385438143a891a6915491a39153914391a971a95185419831)) = box18909_7_gram154_run0 := by decide +kernel

private def box18909_7_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram154_run0.bind (run row18909Orientation.signs 2 0xa8b68695))).map Grid.toRows)
private def box18909_7_gram154_run32 : Option (Grid 12) := box18909_7_gram154_run32Rows.map Grid.ofRows
private theorem box18909_7_gram154_run32_eq : (box18909_7_gram154_run0.bind (run row18909Orientation.signs 2 0xa8b68695)) = box18909_7_gram154_run32 := by decide +kernel

private theorem box18909_7_gram154_run : box18909_7_gram153_left.bind (run row18909Orientation.signs 34 0xa8b68695986598a38653653293a1a691a391a9718541a831321086ba93a7a397a8b6a195619471938653215385438143a891a6915491a39153914391a971a95185419831) = box18909_7_gram154_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0xa8b68695986598a38653653293a1a691a391a9718541a831321086ba93a7a397a8b6a195619471938653215385438143a891a6915491a39153914391a971a95185419831 box18909_7_gram154_run0_eq (box18909_7_gram154_run32_eq)

def box18909_7_gram154 : Tree 12 := .close 34 0xa8b68695986598a38653653293a1a691a391a9718541a831321086ba93a7a397a8b6a195619471938653215385438143a891a6915491a39153914391a971a95185419831
private theorem box18909_7_gram154_checked : box18909_7_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram153_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram154_run (by decide +kernel)

private def box18909_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram153_right.bind (run row18909Orientation.signs 6 0x3120219692a5619464535491))).map Grid.toRows)
private def box18909_7_gram155_run0 : Option (Grid 12) := box18909_7_gram155_run0Rows.map Grid.ofRows
private theorem box18909_7_gram155_run0_eq : (box18909_7_gram153_right.bind (run row18909Orientation.signs 6 0x3120219692a5619464535491)) = box18909_7_gram155_run0 := by decide +kernel

private theorem box18909_7_gram155_run : box18909_7_gram153_right.bind (run row18909Orientation.signs 6 0x3120219692a5619464535491) = box18909_7_gram155_run0 :=
  box18909_7_gram155_run0_eq

def box18909_7_gram155 : Tree 12 := .close 6 0x3120219692a5619464535491
private theorem box18909_7_gram155_checked : box18909_7_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram153_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram155_run (by decide +kernel)

def box18909_7_gram153 : Tree 12 := .split 14 0x6395a19561956532a9715397639575a1a19575938143615265325491 1 9 (36441363266383) box18909_7_gram154 box18909_7_gram155
private theorem box18909_7_gram153_checked : box18909_7_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram152_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram153_run box18909_7_gram153_left_eq box18909_7_gram153_right_eq box18909_7_gram154_checked box18909_7_gram155_checked

private def box18909_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram152_right.bind (run row18909Orientation.signs 32 0xa62121a0a68086baa8b661948653854360a263926472a052653243a172a1a69176917491549192518541a931a831a4314231a03161a021a0a8403210a3975397429692a591a5a4956395a19521957593a253814360a2a0526052653275a164a143a1a691a391a291a971a951a451a031503121303210a397539792a5a4956395a1956195219575936152a05265325491a2917291a9519251))).map Grid.toRows)
private def box18909_7_gram156_run0 : Option (Grid 12) := box18909_7_gram156_run0Rows.map Grid.ofRows
private theorem box18909_7_gram156_run0_eq : (box18909_7_gram152_right.bind (run row18909Orientation.signs 32 0xa62121a0a68086baa8b661948653854360a263926472a052653243a172a1a69176917491549192518541a931a831a4314231a03161a021a0a8403210a3975397429692a591a5a4956395a19521957593a253814360a2a0526052653275a164a143a1a691a391a291a971a951a451a031503121303210a397539792a5a4956395a1956195219575936152a05265325491a2917291a9519251)) = box18909_7_gram156_run0 := by decide +kernel

private def box18909_7_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram156_run0.bind (run row18909Orientation.signs 32 0xa62121a0a68086baa8b661948653854360a263926472a052653243a172a1a69176917491549192518541a931a831a4314231a03161a021a0a8403210a3975397429692a591a5a4956395a19521957593a253814360a2a052))).map Grid.toRows)
private def box18909_7_gram156_run32 : Option (Grid 12) := box18909_7_gram156_run32Rows.map Grid.ofRows
private theorem box18909_7_gram156_run32_eq : (box18909_7_gram156_run0.bind (run row18909Orientation.signs 32 0xa62121a0a68086baa8b661948653854360a263926472a052653243a172a1a69176917491549192518541a931a831a4314231a03161a021a0a8403210a3975397429692a591a5a4956395a19521957593a253814360a2a052)) = box18909_7_gram156_run32 := by decide +kernel

private def box18909_7_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram156_run32.bind (run row18909Orientation.signs 12 0xa62121a0a68086baa8b661948653854360a263926472a052))).map Grid.toRows)
private def box18909_7_gram156_run64 : Option (Grid 12) := box18909_7_gram156_run64Rows.map Grid.ofRows
private theorem box18909_7_gram156_run64_eq : (box18909_7_gram156_run32.bind (run row18909Orientation.signs 12 0xa62121a0a68086baa8b661948653854360a263926472a052)) = box18909_7_gram156_run64 := by decide +kernel

private theorem box18909_7_gram156_run : box18909_7_gram152_right.bind (run row18909Orientation.signs 76 0xa62121a0a68086baa8b661948653854360a263926472a052653243a172a1a69176917491549192518541a931a831a4314231a03161a021a0a8403210a3975397429692a591a5a4956395a19521957593a253814360a2a0526052653275a164a143a1a691a391a291a971a951a451a031503121303210a397539792a5a4956395a1956195219575936152a05265325491a2917291a9519251) = box18909_7_gram156_run64 :=
  run_from_eq row18909Orientation.signs 32 44 0xa62121a0a68086baa8b661948653854360a263926472a052653243a172a1a69176917491549192518541a931a831a4314231a03161a021a0a8403210a3975397429692a591a5a4956395a19521957593a253814360a2a0526052653275a164a143a1a691a391a291a971a951a451a031503121303210a397539792a5a4956395a1956195219575936152a05265325491a2917291a9519251 box18909_7_gram156_run0_eq (run_from_eq row18909Orientation.signs 32 12 0xa62121a0a68086baa8b661948653854360a263926472a052653243a172a1a69176917491549192518541a931a831a4314231a03161a021a0a8403210a3975397429692a591a5a4956395a19521957593a253814360a2a052 box18909_7_gram156_run32_eq (box18909_7_gram156_run64_eq))

def box18909_7_gram156 : Tree 12 := .close 76 0xa62121a0a68086baa8b661948653854360a263926472a052653243a172a1a69176917491549192518541a931a831a4314231a03161a021a0a8403210a3975397429692a591a5a4956395a19521957593a253814360a2a0526052653275a164a143a1a691a391a291a971a951a451a031503121303210a397539792a5a4956395a1956195219575936152a05265325491a2917291a9519251
private theorem box18909_7_gram156_checked : box18909_7_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram152_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram156_run (by decide +kernel)

def box18909_7_gram152 : Tree 12 := .split 16 0x92a5a291a971a19575a1a971a195a971a195a971a19563906397719343919031 5 9 (76890303601881) box18909_7_gram153 box18909_7_gram156
private theorem box18909_7_gram152_checked : box18909_7_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram151_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram152_run box18909_7_gram152_left_eq box18909_7_gram152_right_eq box18909_7_gram153_checked box18909_7_gram156_checked

private def box18909_7_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram151_right.bind (run row18909Orientation.signs 32 0x4296a1957293219361926432a9719251923142314321213032104296a195219364727691a97192514231213032104296a195769364937293219363926192a9719251923121303210a195219361526532749172919251639021303210659321935391923190316390))).map Grid.toRows)
private def box18909_7_gram157_run0 : Option (Grid 12) := box18909_7_gram157_run0Rows.map Grid.ofRows
private theorem box18909_7_gram157_run0_eq : (box18909_7_gram151_right.bind (run row18909Orientation.signs 32 0x4296a1957293219361926432a9719251923142314321213032104296a195219364727691a97192514231213032104296a195769364937293219363926192a9719251923121303210a195219361526532749172919251639021303210659321935391923190316390)) = box18909_7_gram157_run0 := by decide +kernel

private def box18909_7_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram157_run0.bind (run row18909Orientation.signs 20 0x4296a1957293219361926432a9719251923142314321213032104296a195219364727691a9719251))).map Grid.toRows)
private def box18909_7_gram157_run32 : Option (Grid 12) := box18909_7_gram157_run32Rows.map Grid.ofRows
private theorem box18909_7_gram157_run32_eq : (box18909_7_gram157_run0.bind (run row18909Orientation.signs 20 0x4296a1957293219361926432a9719251923142314321213032104296a195219364727691a9719251)) = box18909_7_gram157_run32 := by decide +kernel

private theorem box18909_7_gram157_run : box18909_7_gram151_right.bind (run row18909Orientation.signs 52 0x4296a1957293219361926432a9719251923142314321213032104296a195219364727691a97192514231213032104296a195769364937293219363926192a9719251923121303210a195219361526532749172919251639021303210659321935391923190316390) = box18909_7_gram157_run32 :=
  run_from_eq row18909Orientation.signs 32 20 0x4296a1957293219361926432a9719251923142314321213032104296a195219364727691a97192514231213032104296a195769364937293219363926192a9719251923121303210a195219361526532749172919251639021303210659321935391923190316390 box18909_7_gram157_run0_eq (box18909_7_gram157_run32_eq)

private def box18909_7_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram157_run32 0 0 5 9 (76890303601881) false).map Grid.toRows)
private def box18909_7_gram157_left : Option (Grid 12) := box18909_7_gram157_leftRows.map Grid.ofRows
private theorem box18909_7_gram157_left_eq : splitChild? row18909Orientation.signs box18909_7_gram157_run32 0 0 5 9 (76890303601881) false = box18909_7_gram157_left := by decide +kernel

private def box18909_7_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram157_run32 0 0 5 9 (76890303601881) true).map Grid.toRows)
private def box18909_7_gram157_right : Option (Grid 12) := box18909_7_gram157_rightRows.map Grid.ofRows
private theorem box18909_7_gram157_right_eq : splitChild? row18909Orientation.signs box18909_7_gram157_run32 0 0 5 9 (76890303601881) true = box18909_7_gram157_right := by decide +kernel

private def box18909_7_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram157_left.bind (run row18909Orientation.signs 32 0x82969853865385418143543243214296647276914296729321936472617272a17691a291a97192519231823142314380213032104296a1957293219381436172643272a17691a291a97192514051923142315031213032106395a1952193619265325432549153919251432121303210))).map Grid.toRows)
private def box18909_7_gram158_run0 : Option (Grid 12) := box18909_7_gram158_run0Rows.map Grid.ofRows
private theorem box18909_7_gram158_run0_eq : (box18909_7_gram157_left.bind (run row18909Orientation.signs 32 0x82969853865385418143543243214296647276914296729321936472617272a17691a291a97192519231823142314380213032104296a1957293219381436172643272a17691a291a97192514051923142315031213032106395a1952193619265325432549153919251432121303210)) = box18909_7_gram158_run0 := by decide +kernel

private def box18909_7_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram158_run0.bind (run row18909Orientation.signs 24 0x82969853865385418143543243214296647276914296729321936472617272a17691a291a97192519231823142314380))).map Grid.toRows)
private def box18909_7_gram158_run32 : Option (Grid 12) := box18909_7_gram158_run32Rows.map Grid.ofRows
private theorem box18909_7_gram158_run32_eq : (box18909_7_gram158_run0.bind (run row18909Orientation.signs 24 0x82969853865385418143543243214296647276914296729321936472617272a17691a291a97192519231823142314380)) = box18909_7_gram158_run32 := by decide +kernel

private theorem box18909_7_gram158_run : box18909_7_gram157_left.bind (run row18909Orientation.signs 56 0x82969853865385418143543243214296647276914296729321936472617272a17691a291a97192519231823142314380213032104296a1957293219381436172643272a17691a291a97192514051923142315031213032106395a1952193619265325432549153919251432121303210) = box18909_7_gram158_run32 :=
  run_from_eq row18909Orientation.signs 32 24 0x82969853865385418143543243214296647276914296729321936472617272a17691a291a97192519231823142314380213032104296a1957293219381436172643272a17691a291a97192514051923142315031213032106395a1952193619265325432549153919251432121303210 box18909_7_gram158_run0_eq (box18909_7_gram158_run32_eq)

private def box18909_7_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram158_run32 0 0 1 9 (36441363266383) false).map Grid.toRows)
private def box18909_7_gram158_left : Option (Grid 12) := box18909_7_gram158_leftRows.map Grid.ofRows
private theorem box18909_7_gram158_left_eq : splitChild? row18909Orientation.signs box18909_7_gram158_run32 0 0 1 9 (36441363266383) false = box18909_7_gram158_left := by decide +kernel

private def box18909_7_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram158_run32 0 0 1 9 (36441363266383) true).map Grid.toRows)
private def box18909_7_gram158_right : Option (Grid 12) := box18909_7_gram158_rightRows.map Grid.ofRows
private theorem box18909_7_gram158_right_eq : splitChild? row18909Orientation.signs box18909_7_gram158_run32 0 0 1 9 (36441363266383) true = box18909_7_gram158_right := by decide +kernel

private def box18909_7_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram158_left.bind (run row18909Orientation.signs 8 0x21966183639291328132329192519231))).map Grid.toRows)
private def box18909_7_gram159_run0 : Option (Grid 12) := box18909_7_gram159_run0Rows.map Grid.ofRows
private theorem box18909_7_gram159_run0_eq : (box18909_7_gram158_left.bind (run row18909Orientation.signs 8 0x21966183639291328132329192519231)) = box18909_7_gram159_run0 := by decide +kernel

private theorem box18909_7_gram159_run : box18909_7_gram158_left.bind (run row18909Orientation.signs 8 0x21966183639291328132329192519231) = box18909_7_gram159_run0 :=
  box18909_7_gram159_run0_eq

def box18909_7_gram159 : Tree 12 := .close 8 0x21966183639291328132329192519231
private theorem box18909_7_gram159_checked : box18909_7_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram158_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram159_run (by decide +kernel)

private def box18909_7_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram158_right.bind (run row18909Orientation.signs 2 0x21966194))).map Grid.toRows)
private def box18909_7_gram160_run0 : Option (Grid 12) := box18909_7_gram160_run0Rows.map Grid.ofRows
private theorem box18909_7_gram160_run0_eq : (box18909_7_gram158_right.bind (run row18909Orientation.signs 2 0x21966194)) = box18909_7_gram160_run0 := by decide +kernel

private theorem box18909_7_gram160_run : box18909_7_gram158_right.bind (run row18909Orientation.signs 2 0x21966194) = box18909_7_gram160_run0 :=
  box18909_7_gram160_run0_eq

def box18909_7_gram160 : Tree 12 := .close 2 0x21966194
private theorem box18909_7_gram160_checked : box18909_7_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram158_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram160_run (by decide +kernel)

def box18909_7_gram158 : Tree 12 := .split 56 0x82969853865385418143543243214296647276914296729321936472617272a17691a291a97192519231823142314380213032104296a1957293219381436172643272a17691a291a97192514051923142315031213032106395a1952193619265325432549153919251432121303210 1 9 (36441363266383) box18909_7_gram159 box18909_7_gram160
private theorem box18909_7_gram158_checked : box18909_7_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram157_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram158_run box18909_7_gram158_left_eq box18909_7_gram158_right_eq box18909_7_gram159_checked box18909_7_gram160_checked

private def box18909_7_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram157_right.bind (run row18909Orientation.signs 32 0x91a5a194a4939132a391a971a95192519231a421432121303210a3974296a495a1957193219364725432913276915391a2917291a95192519231423121303210))).map Grid.toRows)
private def box18909_7_gram161_run0 : Option (Grid 12) := box18909_7_gram161_run0Rows.map Grid.ofRows
private theorem box18909_7_gram161_run0_eq : (box18909_7_gram157_right.bind (run row18909Orientation.signs 32 0x91a5a194a4939132a391a971a95192519231a421432121303210a3974296a495a1957193219364725432913276915391a2917291a95192519231423121303210)) = box18909_7_gram161_run0 := by decide +kernel

private theorem box18909_7_gram161_run : box18909_7_gram157_right.bind (run row18909Orientation.signs 32 0x91a5a194a4939132a391a971a95192519231a421432121303210a3974296a495a1957193219364725432913276915391a2917291a95192519231423121303210) = box18909_7_gram161_run0 :=
  box18909_7_gram161_run0_eq

def box18909_7_gram161 : Tree 12 := .close 32 0x91a5a194a4939132a391a971a95192519231a421432121303210a3974296a495a1957193219364725432913276915391a2917291a95192519231423121303210
private theorem box18909_7_gram161_checked : box18909_7_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram157_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram161_run (by decide +kernel)

def box18909_7_gram157 : Tree 12 := .split 52 0x4296a1957293219361926432a9719251923142314321213032104296a195219364727691a97192514231213032104296a195769364937293219363926192a9719251923121303210a195219361526532749172919251639021303210659321935391923190316390 5 9 (76890303601881) box18909_7_gram158 box18909_7_gram161
private theorem box18909_7_gram157_checked : box18909_7_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram151_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram157_run box18909_7_gram157_left_eq box18909_7_gram157_right_eq box18909_7_gram158_checked box18909_7_gram161_checked

def box18909_7_gram151 : Tree 12 := .split 3 0x619472539251 3 9 (-90745389818229) box18909_7_gram152 box18909_7_gram157
private theorem box18909_7_gram151_checked : box18909_7_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram150_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram151_run box18909_7_gram151_left_eq box18909_7_gram151_right_eq box18909_7_gram152_checked box18909_7_gram157_checked

private def box18909_7_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram150_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_7_gram162_run0 : Option (Grid 12) := box18909_7_gram162_run0Rows.map Grid.ofRows
private theorem box18909_7_gram162_run0_eq : (box18909_7_gram150_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_7_gram162_run0 := by decide +kernel

private theorem box18909_7_gram162_run : box18909_7_gram150_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_7_gram162_run0 :=
  box18909_7_gram162_run0_eq

private def box18909_7_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram162_run0 0 0 3 9 (-90745389818229) false).map Grid.toRows)
private def box18909_7_gram162_left : Option (Grid 12) := box18909_7_gram162_leftRows.map Grid.ofRows
private theorem box18909_7_gram162_left_eq : splitChild? row18909Orientation.signs box18909_7_gram162_run0 0 0 3 9 (-90745389818229) false = box18909_7_gram162_left := by decide +kernel

private def box18909_7_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram162_run0 0 0 3 9 (-90745389818229) true).map Grid.toRows)
private def box18909_7_gram162_right : Option (Grid 12) := box18909_7_gram162_rightRows.map Grid.ofRows
private theorem box18909_7_gram162_right_eq : splitChild? row18909Orientation.signs box18909_7_gram162_run0 0 0 3 9 (-90745389818229) true = box18909_7_gram162_right := by decide +kernel

private def box18909_7_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram162_left.bind (run row18909Orientation.signs 31 0x5421213032105496429621966495619591656194645392536532639192612130321021966395619561946453925361526532639565325341639063974391))).map Grid.toRows)
private def box18909_7_gram163_run0 : Option (Grid 12) := box18909_7_gram163_run0Rows.map Grid.ofRows
private theorem box18909_7_gram163_run0_eq : (box18909_7_gram162_left.bind (run row18909Orientation.signs 31 0x5421213032105496429621966495619591656194645392536532639192612130321021966395619561946453925361526532639565325341639063974391)) = box18909_7_gram163_run0 := by decide +kernel

private theorem box18909_7_gram163_run : box18909_7_gram162_left.bind (run row18909Orientation.signs 31 0x5421213032105496429621966495619591656194645392536532639192612130321021966395619561946453925361526532639565325341639063974391) = box18909_7_gram163_run0 :=
  box18909_7_gram163_run0_eq

def box18909_7_gram163 : Tree 12 := .close 31 0x5421213032105496429621966495619591656194645392536532639192612130321021966395619561946453925361526532639565325341639063974391
private theorem box18909_7_gram163_checked : box18909_7_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram162_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram163_run (by decide +kernel)

private def box18909_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram162_right.bind (run row18909Orientation.signs 2 0x71936390))).map Grid.toRows)
private def box18909_7_gram164_run0 : Option (Grid 12) := box18909_7_gram164_run0Rows.map Grid.ofRows
private theorem box18909_7_gram164_run0_eq : (box18909_7_gram162_right.bind (run row18909Orientation.signs 2 0x71936390)) = box18909_7_gram164_run0 := by decide +kernel

private theorem box18909_7_gram164_run : box18909_7_gram162_right.bind (run row18909Orientation.signs 2 0x71936390) = box18909_7_gram164_run0 :=
  box18909_7_gram164_run0_eq

private def box18909_7_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram164_run0 0 0 5 9 (76890303601881) false).map Grid.toRows)
private def box18909_7_gram164_left : Option (Grid 12) := box18909_7_gram164_leftRows.map Grid.ofRows
private theorem box18909_7_gram164_left_eq : splitChild? row18909Orientation.signs box18909_7_gram164_run0 0 0 5 9 (76890303601881) false = box18909_7_gram164_left := by decide +kernel

private def box18909_7_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram164_run0 0 0 5 9 (76890303601881) true).map Grid.toRows)
private def box18909_7_gram164_right : Option (Grid 12) := box18909_7_gram164_rightRows.map Grid.ofRows
private theorem box18909_7_gram164_right_eq : splitChild? row18909Orientation.signs box18909_7_gram164_run0 0 0 5 9 (76890303601881) true = box18909_7_gram164_right := by decide +kernel

private def box18909_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram164_left.bind (run row18909Orientation.signs 26 0x91629261925121303210219661956194645361526532639132102196619464536395615265326593439163904395925354919051))).map Grid.toRows)
private def box18909_7_gram165_run0 : Option (Grid 12) := box18909_7_gram165_run0Rows.map Grid.ofRows
private theorem box18909_7_gram165_run0_eq : (box18909_7_gram164_left.bind (run row18909Orientation.signs 26 0x91629261925121303210219661956194645361526532639132102196619464536395615265326593439163904395925354919051)) = box18909_7_gram165_run0 := by decide +kernel

private theorem box18909_7_gram165_run : box18909_7_gram164_left.bind (run row18909Orientation.signs 26 0x91629261925121303210219661956194645361526532639132102196619464536395615265326593439163904395925354919051) = box18909_7_gram165_run0 :=
  box18909_7_gram165_run0_eq

def box18909_7_gram165 : Tree 12 := .close 26 0x91629261925121303210219661956194645361526532639132102196619464536395615265326593439163904395925354919051
private theorem box18909_7_gram165_checked : box18909_7_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram164_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram165_run (by decide +kernel)

private def box18909_7_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram164_right.bind (run row18909Orientation.signs 13 0x76a175a1a195a971a195a971a195a971615265324395a1956593))).map Grid.toRows)
private def box18909_7_gram166_run0 : Option (Grid 12) := box18909_7_gram166_run0Rows.map Grid.ofRows
private theorem box18909_7_gram166_run0_eq : (box18909_7_gram164_right.bind (run row18909Orientation.signs 13 0x76a175a1a195a971a195a971a195a971615265324395a1956593)) = box18909_7_gram166_run0 := by decide +kernel

private theorem box18909_7_gram166_run : box18909_7_gram164_right.bind (run row18909Orientation.signs 13 0x76a175a1a195a971a195a971a195a971615265324395a1956593) = box18909_7_gram166_run0 :=
  box18909_7_gram166_run0_eq

private def box18909_7_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram166_run0 0 0 1 9 (67030886853590) false).map Grid.toRows)
private def box18909_7_gram166_left : Option (Grid 12) := box18909_7_gram166_leftRows.map Grid.ofRows
private theorem box18909_7_gram166_left_eq : splitChild? row18909Orientation.signs box18909_7_gram166_run0 0 0 1 9 (67030886853590) false = box18909_7_gram166_left := by decide +kernel

private def box18909_7_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram166_run0 0 0 1 9 (67030886853590) true).map Grid.toRows)
private def box18909_7_gram166_right : Option (Grid 12) := box18909_7_gram166_rightRows.map Grid.ofRows
private theorem box18909_7_gram166_right_eq : splitChild? row18909Orientation.signs box18909_7_gram166_run0 0 0 1 9 (67030886853590) true = box18909_7_gram166_right := by decide +kernel

private def box18909_7_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram166_left.bind (run row18909Orientation.signs 29 0x3120219692a5619464726152653272a1a2917291a971647192514231213032104296a19564756194759371939253215376917491549153914391))).map Grid.toRows)
private def box18909_7_gram167_run0 : Option (Grid 12) := box18909_7_gram167_run0Rows.map Grid.ofRows
private theorem box18909_7_gram167_run0_eq : (box18909_7_gram166_left.bind (run row18909Orientation.signs 29 0x3120219692a5619464726152653272a1a2917291a971647192514231213032104296a19564756194759371939253215376917491549153914391)) = box18909_7_gram167_run0 := by decide +kernel

private theorem box18909_7_gram167_run : box18909_7_gram166_left.bind (run row18909Orientation.signs 29 0x3120219692a5619464726152653272a1a2917291a971647192514231213032104296a19564756194759371939253215376917491549153914391) = box18909_7_gram167_run0 :=
  box18909_7_gram167_run0_eq

def box18909_7_gram167 : Tree 12 := .close 29 0x3120219692a5619464726152653272a1a2917291a971647192514231213032104296a19564756194759371939253215376917491549153914391
private theorem box18909_7_gram167_checked : box18909_7_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram166_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram167_run (by decide +kernel)

private def box18909_7_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram166_right.bind (run row18909Orientation.signs 17 0x3120219692a561956194645365326391a971639061947193645354914391a2519051))).map Grid.toRows)
private def box18909_7_gram168_run0 : Option (Grid 12) := box18909_7_gram168_run0Rows.map Grid.ofRows
private theorem box18909_7_gram168_run0_eq : (box18909_7_gram166_right.bind (run row18909Orientation.signs 17 0x3120219692a561956194645365326391a971639061947193645354914391a2519051)) = box18909_7_gram168_run0 := by decide +kernel

private theorem box18909_7_gram168_run : box18909_7_gram166_right.bind (run row18909Orientation.signs 17 0x3120219692a561956194645365326391a971639061947193645354914391a2519051) = box18909_7_gram168_run0 :=
  box18909_7_gram168_run0_eq

def box18909_7_gram168 : Tree 12 := .close 17 0x3120219692a561956194645365326391a971639061947193645354914391a2519051
private theorem box18909_7_gram168_checked : box18909_7_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram166_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram168_run (by decide +kernel)

def box18909_7_gram166 : Tree 12 := .split 13 0x76a175a1a195a971a195a971a195a971615265324395a1956593 1 9 (67030886853590) box18909_7_gram167 box18909_7_gram168
private theorem box18909_7_gram166_checked : box18909_7_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram164_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram166_run box18909_7_gram166_left_eq box18909_7_gram166_right_eq box18909_7_gram167_checked box18909_7_gram168_checked

def box18909_7_gram164 : Tree 12 := .split 2 0x71936390 5 9 (76890303601881) box18909_7_gram165 box18909_7_gram166
private theorem box18909_7_gram164_checked : box18909_7_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram162_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram164_run box18909_7_gram164_left_eq box18909_7_gram164_right_eq box18909_7_gram165_checked box18909_7_gram166_checked

def box18909_7_gram162 : Tree 12 := .split 2 0x54919051 3 9 (-90745389818229) box18909_7_gram163 box18909_7_gram164
private theorem box18909_7_gram162_checked : box18909_7_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram150_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram162_run box18909_7_gram162_left_eq box18909_7_gram162_right_eq box18909_7_gram163_checked box18909_7_gram164_checked

def box18909_7_gram150 : Tree 12 := .split 1 0x9051 1 9 (51736125059987) box18909_7_gram151 box18909_7_gram162
theorem box18909_7_gram150_checked : box18909_7_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram149_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram150_run box18909_7_gram150_left_eq box18909_7_gram150_right_eq box18909_7_gram151_checked box18909_7_gram162_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
