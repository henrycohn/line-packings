module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

/-! # Gram checks for row 18909 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_9_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram163_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_9_gram164_run0 : Option (Grid 12) := box18909_9_gram164_run0Rows.map Grid.ofRows
private theorem box18909_9_gram164_run0_eq : (box18909_9_gram163_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_9_gram164_run0 := by decide +kernel

private theorem box18909_9_gram164_run : box18909_9_gram163_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_9_gram164_run0 :=
  box18909_9_gram164_run0_eq

private def box18909_9_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram164_run0 0 0 1 9 (53376985817371) false).map Grid.toRows)
private def box18909_9_gram164_left : Option (Grid 12) := box18909_9_gram164_leftRows.map Grid.ofRows
private theorem box18909_9_gram164_left_eq : splitChild? row18909Orientation.signs box18909_9_gram164_run0 0 0 1 9 (53376985817371) false = box18909_9_gram164_left := by decide +kernel

private def box18909_9_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram164_run0 0 0 1 9 (53376985817371) true).map Grid.toRows)
private def box18909_9_gram164_right : Option (Grid 12) := box18909_9_gram164_rightRows.map Grid.ofRows
private theorem box18909_9_gram164_right_eq : splitChild? row18909Orientation.signs box18909_9_gram164_run0 0 0 1 9 (53376985817371) true = box18909_9_gram164_right := by decide +kernel

private def box18909_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram164_left.bind (run row18909Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box18909_9_gram165_run0 : Option (Grid 12) := box18909_9_gram165_run0Rows.map Grid.ofRows
private theorem box18909_9_gram165_run0_eq : (box18909_9_gram164_left.bind (run row18909Orientation.signs 2 0x43919031)) = box18909_9_gram165_run0 := by decide +kernel

private theorem box18909_9_gram165_run : box18909_9_gram164_left.bind (run row18909Orientation.signs 2 0x43919031) = box18909_9_gram165_run0 :=
  box18909_9_gram165_run0_eq

private def box18909_9_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram165_run0 0 0 3 9 (-92379220116637) false).map Grid.toRows)
private def box18909_9_gram165_left : Option (Grid 12) := box18909_9_gram165_leftRows.map Grid.ofRows
private theorem box18909_9_gram165_left_eq : splitChild? row18909Orientation.signs box18909_9_gram165_run0 0 0 3 9 (-92379220116637) false = box18909_9_gram165_left := by decide +kernel

private def box18909_9_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram165_run0 0 0 3 9 (-92379220116637) true).map Grid.toRows)
private def box18909_9_gram165_right : Option (Grid 12) := box18909_9_gram165_rightRows.map Grid.ofRows
private theorem box18909_9_gram165_right_eq : splitChild? row18909Orientation.signs box18909_9_gram165_run0 0 0 3 9 (-92379220116637) true = box18909_9_gram165_right := by decide +kernel

private def box18909_9_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram165_left.bind (run row18909Orientation.signs 14 0xa971a19575a1a9716395a1956532a971a195a971a195639063977193))).map Grid.toRows)
private def box18909_9_gram166_run0 : Option (Grid 12) := box18909_9_gram166_run0Rows.map Grid.ofRows
private theorem box18909_9_gram166_run0_eq : (box18909_9_gram165_left.bind (run row18909Orientation.signs 14 0xa971a19575a1a9716395a1956532a971a195a971a195639063977193)) = box18909_9_gram166_run0 := by decide +kernel

private theorem box18909_9_gram166_run : box18909_9_gram165_left.bind (run row18909Orientation.signs 14 0xa971a19575a1a9716395a1956532a971a195a971a195639063977193) = box18909_9_gram166_run0 :=
  box18909_9_gram166_run0_eq

private def box18909_9_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram166_run0 0 0 5 9 (80018685767666) false).map Grid.toRows)
private def box18909_9_gram166_left : Option (Grid 12) := box18909_9_gram166_leftRows.map Grid.ofRows
private theorem box18909_9_gram166_left_eq : splitChild? row18909Orientation.signs box18909_9_gram166_run0 0 0 5 9 (80018685767666) false = box18909_9_gram166_left := by decide +kernel

private def box18909_9_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram166_run0 0 0 5 9 (80018685767666) true).map Grid.toRows)
private def box18909_9_gram166_right : Option (Grid 12) := box18909_9_gram166_rightRows.map Grid.ofRows
private theorem box18909_9_gram166_right_eq : splitChild? row18909Orientation.signs box18909_9_gram166_run0 0 0 5 9 (80018685767666) true = box18909_9_gram166_right := by decide +kernel

private def box18909_9_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram166_left.bind (run row18909Orientation.signs 6 0x92a5a971a2516395a1956152))).map Grid.toRows)
private def box18909_9_gram167_run0 : Option (Grid 12) := box18909_9_gram167_run0Rows.map Grid.ofRows
private theorem box18909_9_gram167_run0_eq : (box18909_9_gram166_left.bind (run row18909Orientation.signs 6 0x92a5a971a2516395a1956152)) = box18909_9_gram167_run0 := by decide +kernel

private theorem box18909_9_gram167_run : box18909_9_gram166_left.bind (run row18909Orientation.signs 6 0x92a5a971a2516395a1956152) = box18909_9_gram167_run0 :=
  box18909_9_gram167_run0_eq

private def box18909_9_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram167_run0 0 0 1 9 (38347196339642) false).map Grid.toRows)
private def box18909_9_gram167_left : Option (Grid 12) := box18909_9_gram167_leftRows.map Grid.ofRows
private theorem box18909_9_gram167_left_eq : splitChild? row18909Orientation.signs box18909_9_gram167_run0 0 0 1 9 (38347196339642) false = box18909_9_gram167_left := by decide +kernel

private def box18909_9_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram167_run0 0 0 1 9 (38347196339642) true).map Grid.toRows)
private def box18909_9_gram167_right : Option (Grid 12) := box18909_9_gram167_rightRows.map Grid.ofRows
private theorem box18909_9_gram167_right_eq : splitChild? row18909Orientation.signs box18909_9_gram167_run0 0 0 1 9 (38347196339642) true = box18909_9_gram167_right := by decide +kernel

private def box18909_9_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram167_left.bind (run row18909Orientation.signs 30 0x63baa6b8b3a8a397a8b6639586536532a691a391a971a9518541a8313210a3976395a1956195215381436532a8915491a39153914391a971a9519831))).map Grid.toRows)
private def box18909_9_gram168_run0 : Option (Grid 12) := box18909_9_gram168_run0Rows.map Grid.ofRows
private theorem box18909_9_gram168_run0_eq : (box18909_9_gram167_left.bind (run row18909Orientation.signs 30 0x63baa6b8b3a8a397a8b6639586536532a691a391a971a9518541a8313210a3976395a1956195215381436532a8915491a39153914391a971a9519831)) = box18909_9_gram168_run0 := by decide +kernel

private theorem box18909_9_gram168_run : box18909_9_gram167_left.bind (run row18909Orientation.signs 30 0x63baa6b8b3a8a397a8b6639586536532a691a391a971a9518541a8313210a3976395a1956195215381436532a8915491a39153914391a971a9519831) = box18909_9_gram168_run0 :=
  box18909_9_gram168_run0_eq

def box18909_9_gram168 : Tree 12 := .close 30 0x63baa6b8b3a8a397a8b6639586536532a691a391a971a9518541a8313210a3976395a1956195215381436532a8915491a39153914391a971a9519831
private theorem box18909_9_gram168_checked : box18909_9_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram167_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram168_run (by decide +kernel)

private def box18909_9_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram167_right.bind (run row18909Orientation.signs 8 0x31202196619561946453653254914391))).map Grid.toRows)
private def box18909_9_gram169_run0 : Option (Grid 12) := box18909_9_gram169_run0Rows.map Grid.ofRows
private theorem box18909_9_gram169_run0_eq : (box18909_9_gram167_right.bind (run row18909Orientation.signs 8 0x31202196619561946453653254914391)) = box18909_9_gram169_run0 := by decide +kernel

private theorem box18909_9_gram169_run : box18909_9_gram167_right.bind (run row18909Orientation.signs 8 0x31202196619561946453653254914391) = box18909_9_gram169_run0 :=
  box18909_9_gram169_run0_eq

def box18909_9_gram169 : Tree 12 := .close 8 0x31202196619561946453653254914391
private theorem box18909_9_gram169_checked : box18909_9_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram167_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram169_run (by decide +kernel)

def box18909_9_gram167 : Tree 12 := .split 6 0x92a5a971a2516395a1956152 1 9 (38347196339642) box18909_9_gram168 box18909_9_gram169
private theorem box18909_9_gram167_checked : box18909_9_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram166_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram167_run box18909_9_gram167_left_eq box18909_9_gram167_right_eq box18909_9_gram168_checked box18909_9_gram169_checked

private def box18909_9_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram166_right.bind (run row18909Orientation.signs 32 0x9862984286919251823161a021a04280321086baa8b68296429692a591a5a195219598a38653a253814360a26392a052653264a143a140a1a69185916391a971a95192518541a831a4318231a03161a021a0a310321086ba63bab3a8a397539792a591a56395a195219598a381a375937193a25360a2a0526052653243a1a691a391a971a951a831a0315031a8402130a2103210a397539792a591a5a495a1952195759381436152a052653275a143a1a391a291a971a951a451a031a397539792a5a4956395a1956195a05265325491a291a9519251))).map Grid.toRows)
private def box18909_9_gram170_run0 : Option (Grid 12) := box18909_9_gram170_run0Rows.map Grid.ofRows
private theorem box18909_9_gram170_run0_eq : (box18909_9_gram166_right.bind (run row18909Orientation.signs 32 0x9862984286919251823161a021a04280321086baa8b68296429692a591a5a195219598a38653a253814360a26392a052653264a143a140a1a69185916391a971a95192518541a831a4318231a03161a021a0a310321086ba63bab3a8a397539792a591a56395a195219598a381a375937193a25360a2a0526052653243a1a691a391a971a951a831a0315031a8402130a2103210a397539792a591a5a495a1952195759381436152a052653275a143a1a391a291a971a951a451a031a397539792a5a4956395a1956195a05265325491a291a9519251)) = box18909_9_gram170_run0 := by decide +kernel

private def box18909_9_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram170_run0.bind (run row18909Orientation.signs 32 0x9862984286919251823161a021a04280321086baa8b68296429692a591a5a195219598a38653a253814360a26392a052653264a143a140a1a69185916391a971a95192518541a831a4318231a03161a021a0a310321086ba63bab3a8a397539792a591a56395a195219598a381a375937193a25360a2a0526052653243a1a691a391a971a951a831a0315031a8402130a2103210a397))).map Grid.toRows)
private def box18909_9_gram170_run32 : Option (Grid 12) := box18909_9_gram170_run32Rows.map Grid.ofRows
private theorem box18909_9_gram170_run32_eq : (box18909_9_gram170_run0.bind (run row18909Orientation.signs 32 0x9862984286919251823161a021a04280321086baa8b68296429692a591a5a195219598a38653a253814360a26392a052653264a143a140a1a69185916391a971a95192518541a831a4318231a03161a021a0a310321086ba63bab3a8a397539792a591a56395a195219598a381a375937193a25360a2a0526052653243a1a691a391a971a951a831a0315031a8402130a2103210a397)) = box18909_9_gram170_run32 := by decide +kernel

private def box18909_9_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram170_run32.bind (run row18909Orientation.signs 32 0x9862984286919251823161a021a04280321086baa8b68296429692a591a5a195219598a38653a253814360a26392a052653264a143a140a1a69185916391a971a95192518541a831a4318231a03161a021a0a3103210))).map Grid.toRows)
private def box18909_9_gram170_run64 : Option (Grid 12) := box18909_9_gram170_run64Rows.map Grid.ofRows
private theorem box18909_9_gram170_run64_eq : (box18909_9_gram170_run32.bind (run row18909Orientation.signs 32 0x9862984286919251823161a021a04280321086baa8b68296429692a591a5a195219598a38653a253814360a26392a052653264a143a140a1a69185916391a971a95192518541a831a4318231a03161a021a0a3103210)) = box18909_9_gram170_run64 := by decide +kernel

private def box18909_9_gram170_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram170_run64.bind (run row18909Orientation.signs 11 0x9862984286919251823161a021a04280321086baa8b6))).map Grid.toRows)
private def box18909_9_gram170_run96 : Option (Grid 12) := box18909_9_gram170_run96Rows.map Grid.ofRows
private theorem box18909_9_gram170_run96_eq : (box18909_9_gram170_run64.bind (run row18909Orientation.signs 11 0x9862984286919251823161a021a04280321086baa8b6)) = box18909_9_gram170_run96 := by decide +kernel

private theorem box18909_9_gram170_run : box18909_9_gram166_right.bind (run row18909Orientation.signs 107 0x9862984286919251823161a021a04280321086baa8b68296429692a591a5a195219598a38653a253814360a26392a052653264a143a140a1a69185916391a971a95192518541a831a4318231a03161a021a0a310321086ba63bab3a8a397539792a591a56395a195219598a381a375937193a25360a2a0526052653243a1a691a391a971a951a831a0315031a8402130a2103210a397539792a591a5a495a1952195759381436152a052653275a143a1a391a291a971a951a451a031a397539792a5a4956395a1956195a05265325491a291a9519251) = box18909_9_gram170_run96 :=
  run_from_eq row18909Orientation.signs 32 75 0x9862984286919251823161a021a04280321086baa8b68296429692a591a5a195219598a38653a253814360a26392a052653264a143a140a1a69185916391a971a95192518541a831a4318231a03161a021a0a310321086ba63bab3a8a397539792a591a56395a195219598a381a375937193a25360a2a0526052653243a1a691a391a971a951a831a0315031a8402130a2103210a397539792a591a5a495a1952195759381436152a052653275a143a1a391a291a971a951a451a031a397539792a5a4956395a1956195a05265325491a291a9519251 box18909_9_gram170_run0_eq (run_from_eq row18909Orientation.signs 32 43 0x9862984286919251823161a021a04280321086baa8b68296429692a591a5a195219598a38653a253814360a26392a052653264a143a140a1a69185916391a971a95192518541a831a4318231a03161a021a0a310321086ba63bab3a8a397539792a591a56395a195219598a381a375937193a25360a2a0526052653243a1a691a391a971a951a831a0315031a8402130a2103210a397 box18909_9_gram170_run32_eq (run_from_eq row18909Orientation.signs 32 11 0x9862984286919251823161a021a04280321086baa8b68296429692a591a5a195219598a38653a253814360a26392a052653264a143a140a1a69185916391a971a95192518541a831a4318231a03161a021a0a3103210 box18909_9_gram170_run64_eq (box18909_9_gram170_run96_eq)))

def box18909_9_gram170 : Tree 12 := .close 107 0x9862984286919251823161a021a04280321086baa8b68296429692a591a5a195219598a38653a253814360a26392a052653264a143a140a1a69185916391a971a95192518541a831a4318231a03161a021a0a310321086ba63bab3a8a397539792a591a56395a195219598a381a375937193a25360a2a0526052653243a1a691a391a971a951a831a0315031a8402130a2103210a397539792a591a5a495a1952195759381436152a052653275a143a1a391a291a971a951a451a031a397539792a5a4956395a1956195a05265325491a291a9519251
private theorem box18909_9_gram170_checked : box18909_9_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram166_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram170_run (by decide +kernel)

def box18909_9_gram166 : Tree 12 := .split 14 0xa971a19575a1a9716395a1956532a971a195a971a195639063977193 5 9 (80018685767666) box18909_9_gram167 box18909_9_gram170
private theorem box18909_9_gram166_checked : box18909_9_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram165_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram166_run box18909_9_gram166_left_eq box18909_9_gram166_right_eq box18909_9_gram167_checked box18909_9_gram170_checked

private def box18909_9_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram165_right.bind (run row18909Orientation.signs 32 0x6493639292312130321021939251213032107693219363929251923163902130321021936152605265327491925190515021639092302130321065932153539190316390))).map Grid.toRows)
private def box18909_9_gram171_run0 : Option (Grid 12) := box18909_9_gram171_run0Rows.map Grid.ofRows
private theorem box18909_9_gram171_run0_eq : (box18909_9_gram165_right.bind (run row18909Orientation.signs 32 0x6493639292312130321021939251213032107693219363929251923163902130321021936152605265327491925190515021639092302130321065932153539190316390)) = box18909_9_gram171_run0 := by decide +kernel

private def box18909_9_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram171_run0.bind (run row18909Orientation.signs 2 0x64936392))).map Grid.toRows)
private def box18909_9_gram171_run32 : Option (Grid 12) := box18909_9_gram171_run32Rows.map Grid.ofRows
private theorem box18909_9_gram171_run32_eq : (box18909_9_gram171_run0.bind (run row18909Orientation.signs 2 0x64936392)) = box18909_9_gram171_run32 := by decide +kernel

private theorem box18909_9_gram171_run : box18909_9_gram165_right.bind (run row18909Orientation.signs 34 0x6493639292312130321021939251213032107693219363929251923163902130321021936152605265327491925190515021639092302130321065932153539190316390) = box18909_9_gram171_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x6493639292312130321021939251213032107693219363929251923163902130321021936152605265327491925190515021639092302130321065932153539190316390 box18909_9_gram171_run0_eq (box18909_9_gram171_run32_eq)

private def box18909_9_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram171_run32 0 0 5 9 (80018685767666) false).map Grid.toRows)
private def box18909_9_gram171_left : Option (Grid 12) := box18909_9_gram171_leftRows.map Grid.ofRows
private theorem box18909_9_gram171_left_eq : splitChild? row18909Orientation.signs box18909_9_gram171_run32 0 0 5 9 (80018685767666) false = box18909_9_gram171_left := by decide +kernel

private def box18909_9_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram171_run32 0 0 5 9 (80018685767666) true).map Grid.toRows)
private def box18909_9_gram171_right : Option (Grid 12) := box18909_9_gram171_rightRows.map Grid.ofRows
private theorem box18909_9_gram171_right_eq : splitChild? row18909Orientation.signs box18909_9_gram171_run32 0 0 5 9 (80018685767666) true = box18909_9_gram171_right := by decide +kernel

private def box18909_9_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram171_left.bind (run row18909Orientation.signs 32 0x4321429664724296729372a17691a291a971a195729321936192a97192519231423121303210a1952193a9719251923121303210a1952193a971925121303210a1952193a971925121303210a195))).map Grid.toRows)
private def box18909_9_gram172_run0 : Option (Grid 12) := box18909_9_gram172_run0Rows.map Grid.ofRows
private theorem box18909_9_gram172_run0_eq : (box18909_9_gram171_left.bind (run row18909Orientation.signs 32 0x4321429664724296729372a17691a291a971a195729321936192a97192519231423121303210a1952193a9719251923121303210a1952193a971925121303210a1952193a971925121303210a195)) = box18909_9_gram172_run0 := by decide +kernel

private def box18909_9_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram172_run0.bind (run row18909Orientation.signs 7 0x4321429664724296729372a17691))).map Grid.toRows)
private def box18909_9_gram172_run32 : Option (Grid 12) := box18909_9_gram172_run32Rows.map Grid.ofRows
private theorem box18909_9_gram172_run32_eq : (box18909_9_gram172_run0.bind (run row18909Orientation.signs 7 0x4321429664724296729372a17691)) = box18909_9_gram172_run32 := by decide +kernel

private theorem box18909_9_gram172_run : box18909_9_gram171_left.bind (run row18909Orientation.signs 39 0x4321429664724296729372a17691a291a971a195729321936192a97192519231423121303210a1952193a9719251923121303210a1952193a971925121303210a1952193a971925121303210a195) = box18909_9_gram172_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x4321429664724296729372a17691a291a971a195729321936192a97192519231423121303210a1952193a9719251923121303210a1952193a971925121303210a1952193a971925121303210a195 box18909_9_gram172_run0_eq (box18909_9_gram172_run32_eq)

private def box18909_9_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram172_run32 0 0 1 9 (38347196339642) false).map Grid.toRows)
private def box18909_9_gram172_left : Option (Grid 12) := box18909_9_gram172_leftRows.map Grid.ofRows
private theorem box18909_9_gram172_left_eq : splitChild? row18909Orientation.signs box18909_9_gram172_run32 0 0 1 9 (38347196339642) false = box18909_9_gram172_left := by decide +kernel

private def box18909_9_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram172_run32 0 0 1 9 (38347196339642) true).map Grid.toRows)
private def box18909_9_gram172_right : Option (Grid 12) := box18909_9_gram172_rightRows.map Grid.ofRows
private theorem box18909_9_gram172_right_eq : splitChild? row18909Orientation.signs box18909_9_gram172_run32 0 0 1 9 (38347196339642) true = box18909_9_gram172_right := by decide +kernel

private def box18909_9_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram172_left.bind (run row18909Orientation.signs 6 0x915292312130321021959231))).map Grid.toRows)
private def box18909_9_gram173_run0 : Option (Grid 12) := box18909_9_gram173_run0Rows.map Grid.ofRows
private theorem box18909_9_gram173_run0_eq : (box18909_9_gram172_left.bind (run row18909Orientation.signs 6 0x915292312130321021959231)) = box18909_9_gram173_run0 := by decide +kernel

private theorem box18909_9_gram173_run : box18909_9_gram172_left.bind (run row18909Orientation.signs 6 0x915292312130321021959231) = box18909_9_gram173_run0 :=
  box18909_9_gram173_run0_eq

def box18909_9_gram173 : Tree 12 := .close 6 0x915292312130321021959231
private theorem box18909_9_gram173_checked : box18909_9_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram172_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram173_run (by decide +kernel)

private def box18909_9_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram172_right.bind (run row18909Orientation.signs 9 0x219661946453925361926532549153919251))).map Grid.toRows)
private def box18909_9_gram174_run0 : Option (Grid 12) := box18909_9_gram174_run0Rows.map Grid.ofRows
private theorem box18909_9_gram174_run0_eq : (box18909_9_gram172_right.bind (run row18909Orientation.signs 9 0x219661946453925361926532549153919251)) = box18909_9_gram174_run0 := by decide +kernel

private theorem box18909_9_gram174_run : box18909_9_gram172_right.bind (run row18909Orientation.signs 9 0x219661946453925361926532549153919251) = box18909_9_gram174_run0 :=
  box18909_9_gram174_run0_eq

def box18909_9_gram174 : Tree 12 := .close 9 0x219661946453925361926532549153919251
private theorem box18909_9_gram174_checked : box18909_9_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram172_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram174_run (by decide +kernel)

def box18909_9_gram172 : Tree 12 := .split 39 0x4321429664724296729372a17691a291a971a195729321936192a97192519231423121303210a1952193a9719251923121303210a1952193a971925121303210a1952193a971925121303210a195 1 9 (38347196339642) box18909_9_gram173 box18909_9_gram174
private theorem box18909_9_gram172_checked : box18909_9_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram171_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram172_run box18909_9_gram172_left_eq box18909_9_gram172_right_eq box18909_9_gram173_checked box18909_9_gram174_checked

private def box18909_9_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram171_right.bind (run row18909Orientation.signs 24 0x963292619231632121303210219661946192643291329251923142314321213032104296639521936392925121303210))).map Grid.toRows)
private def box18909_9_gram175_run0 : Option (Grid 12) := box18909_9_gram175_run0Rows.map Grid.ofRows
private theorem box18909_9_gram175_run0_eq : (box18909_9_gram171_right.bind (run row18909Orientation.signs 24 0x963292619231632121303210219661946192643291329251923142314321213032104296639521936392925121303210)) = box18909_9_gram175_run0 := by decide +kernel

private theorem box18909_9_gram175_run : box18909_9_gram171_right.bind (run row18909Orientation.signs 24 0x963292619231632121303210219661946192643291329251923142314321213032104296639521936392925121303210) = box18909_9_gram175_run0 :=
  box18909_9_gram175_run0_eq

def box18909_9_gram175 : Tree 12 := .close 24 0x963292619231632121303210219661946192643291329251923142314321213032104296639521936392925121303210
private theorem box18909_9_gram175_checked : box18909_9_gram175.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram171_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram175_run (by decide +kernel)

def box18909_9_gram171 : Tree 12 := .split 34 0x6493639292312130321021939251213032107693219363929251923163902130321021936152605265327491925190515021639092302130321065932153539190316390 5 9 (80018685767666) box18909_9_gram172 box18909_9_gram175
private theorem box18909_9_gram171_checked : box18909_9_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram165_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram171_run box18909_9_gram171_left_eq box18909_9_gram171_right_eq box18909_9_gram172_checked box18909_9_gram175_checked

def box18909_9_gram165 : Tree 12 := .split 2 0x43919031 3 9 (-92379220116637) box18909_9_gram166 box18909_9_gram171
private theorem box18909_9_gram165_checked : box18909_9_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram164_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram165_run box18909_9_gram165_left_eq box18909_9_gram165_right_eq box18909_9_gram166_checked box18909_9_gram171_checked

private def box18909_9_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram164_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_9_gram176_run0 : Option (Grid 12) := box18909_9_gram176_run0Rows.map Grid.ofRows
private theorem box18909_9_gram176_run0_eq : (box18909_9_gram164_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_9_gram176_run0 := by decide +kernel

private theorem box18909_9_gram176_run : box18909_9_gram164_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_9_gram176_run0 :=
  box18909_9_gram176_run0_eq

private def box18909_9_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram176_run0 0 0 3 9 (-92379220116637) false).map Grid.toRows)
private def box18909_9_gram176_left : Option (Grid 12) := box18909_9_gram176_leftRows.map Grid.ofRows
private theorem box18909_9_gram176_left_eq : splitChild? row18909Orientation.signs box18909_9_gram176_run0 0 0 3 9 (-92379220116637) false = box18909_9_gram176_left := by decide +kernel

private def box18909_9_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram176_run0 0 0 3 9 (-92379220116637) true).map Grid.toRows)
private def box18909_9_gram176_right : Option (Grid 12) := box18909_9_gram176_rightRows.map Grid.ofRows
private theorem box18909_9_gram176_right_eq : splitChild? row18909Orientation.signs box18909_9_gram176_run0 0 0 3 9 (-92379220116637) true = box18909_9_gram176_right := by decide +kernel

private def box18909_9_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram176_left.bind (run row18909Orientation.signs 15 0x215360525021213032102130321021532130321021535341639743919031))).map Grid.toRows)
private def box18909_9_gram177_run0 : Option (Grid 12) := box18909_9_gram177_run0Rows.map Grid.ofRows
private theorem box18909_9_gram177_run0_eq : (box18909_9_gram176_left.bind (run row18909Orientation.signs 15 0x215360525021213032102130321021532130321021535341639743919031)) = box18909_9_gram177_run0 := by decide +kernel

private theorem box18909_9_gram177_run : box18909_9_gram176_left.bind (run row18909Orientation.signs 15 0x215360525021213032102130321021532130321021535341639743919031) = box18909_9_gram177_run0 :=
  box18909_9_gram177_run0_eq

private def box18909_9_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram177_run0 0 0 5 9 (80018685767666) false).map Grid.toRows)
private def box18909_9_gram177_left : Option (Grid 12) := box18909_9_gram177_leftRows.map Grid.ofRows
private theorem box18909_9_gram177_left_eq : splitChild? row18909Orientation.signs box18909_9_gram177_run0 0 0 5 9 (80018685767666) false = box18909_9_gram177_left := by decide +kernel

private def box18909_9_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram177_run0 0 0 5 9 (80018685767666) true).map Grid.toRows)
private def box18909_9_gram177_right : Option (Grid 12) := box18909_9_gram177_rightRows.map Grid.ofRows
private theorem box18909_9_gram177_right_eq : splitChild? row18909Orientation.signs box18909_9_gram177_run0 0 0 5 9 (80018685767666) true = box18909_9_gram177_right := by decide +kernel

private def box18909_9_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram177_left.bind (run row18909Orientation.signs 32 0x96519541652154212130321054964296219664956195916561946453925342536532639121303210219663956195619464539253615265325491539163903210))).map Grid.toRows)
private def box18909_9_gram178_run0 : Option (Grid 12) := box18909_9_gram178_run0Rows.map Grid.ofRows
private theorem box18909_9_gram178_run0_eq : (box18909_9_gram177_left.bind (run row18909Orientation.signs 32 0x96519541652154212130321054964296219664956195916561946453925342536532639121303210219663956195619464539253615265325491539163903210)) = box18909_9_gram178_run0 := by decide +kernel

private theorem box18909_9_gram178_run : box18909_9_gram177_left.bind (run row18909Orientation.signs 32 0x96519541652154212130321054964296219664956195916561946453925342536532639121303210219663956195619464539253615265325491539163903210) = box18909_9_gram178_run0 :=
  box18909_9_gram178_run0_eq

def box18909_9_gram178 : Tree 12 := .close 32 0x96519541652154212130321054964296219664956195916561946453925342536532639121303210219663956195619464539253615265325491539163903210
private theorem box18909_9_gram178_checked : box18909_9_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram177_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram178_run (by decide +kernel)

private def box18909_9_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram177_right.bind (run row18909Orientation.signs 32 0x31202196916592535362615265326591926163212130321021966395619561946453653263913210219663956195619464536152653263959253653254916390))).map Grid.toRows)
private def box18909_9_gram179_run0 : Option (Grid 12) := box18909_9_gram179_run0Rows.map Grid.ofRows
private theorem box18909_9_gram179_run0_eq : (box18909_9_gram177_right.bind (run row18909Orientation.signs 32 0x31202196916592535362615265326591926163212130321021966395619561946453653263913210219663956195619464536152653263959253653254916390)) = box18909_9_gram179_run0 := by decide +kernel

private theorem box18909_9_gram179_run : box18909_9_gram177_right.bind (run row18909Orientation.signs 32 0x31202196916592535362615265326591926163212130321021966395619561946453653263913210219663956195619464536152653263959253653254916390) = box18909_9_gram179_run0 :=
  box18909_9_gram179_run0_eq

def box18909_9_gram179 : Tree 12 := .close 32 0x31202196916592535362615265326591926163212130321021966395619561946453653263913210219663956195619464536152653263959253653254916390
private theorem box18909_9_gram179_checked : box18909_9_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram177_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram179_run (by decide +kernel)

def box18909_9_gram177 : Tree 12 := .split 15 0x215360525021213032102130321021532130321021535341639743919031 5 9 (80018685767666) box18909_9_gram178 box18909_9_gram179
private theorem box18909_9_gram177_checked : box18909_9_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram176_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram177_run box18909_9_gram177_left_eq box18909_9_gram177_right_eq box18909_9_gram178_checked box18909_9_gram179_checked

private def box18909_9_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram176_right.bind (run row18909Orientation.signs 2 0x71936390))).map Grid.toRows)
private def box18909_9_gram180_run0 : Option (Grid 12) := box18909_9_gram180_run0Rows.map Grid.ofRows
private theorem box18909_9_gram180_run0_eq : (box18909_9_gram176_right.bind (run row18909Orientation.signs 2 0x71936390)) = box18909_9_gram180_run0 := by decide +kernel

private theorem box18909_9_gram180_run : box18909_9_gram176_right.bind (run row18909Orientation.signs 2 0x71936390) = box18909_9_gram180_run0 :=
  box18909_9_gram180_run0_eq

private def box18909_9_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram180_run0 0 0 5 9 (80018685767666) false).map Grid.toRows)
private def box18909_9_gram180_left : Option (Grid 12) := box18909_9_gram180_leftRows.map Grid.ofRows
private theorem box18909_9_gram180_left_eq : splitChild? row18909Orientation.signs box18909_9_gram180_run0 0 0 5 9 (80018685767666) false = box18909_9_gram180_left := by decide +kernel

private def box18909_9_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram180_run0 0 0 5 9 (80018685767666) true).map Grid.toRows)
private def box18909_9_gram180_right : Option (Grid 12) := box18909_9_gram180_rightRows.map Grid.ofRows
private theorem box18909_9_gram180_right_eq : splitChild? row18909Orientation.signs box18909_9_gram180_run0 0 0 5 9 (80018685767666) true = box18909_9_gram180_right := by decide +kernel

private def box18909_9_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram180_left.bind (run row18909Orientation.signs 24 0xa195a971a195a971a195a971a195a9716395a1956532a971a19565937253a97163904395a195a9757593925375919051))).map Grid.toRows)
private def box18909_9_gram181_run0 : Option (Grid 12) := box18909_9_gram181_run0Rows.map Grid.ofRows
private theorem box18909_9_gram181_run0_eq : (box18909_9_gram180_left.bind (run row18909Orientation.signs 24 0xa195a971a195a971a195a971a195a9716395a1956532a971a19565937253a97163904395a195a9757593925375919051)) = box18909_9_gram181_run0 := by decide +kernel

private theorem box18909_9_gram181_run : box18909_9_gram180_left.bind (run row18909Orientation.signs 24 0xa195a971a195a971a195a971a195a9716395a1956532a971a19565937253a97163904395a195a9757593925375919051) = box18909_9_gram181_run0 :=
  box18909_9_gram181_run0_eq

private def box18909_9_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram181_run0 0 0 1 9 (68406775295099) false).map Grid.toRows)
private def box18909_9_gram181_left : Option (Grid 12) := box18909_9_gram181_leftRows.map Grid.ofRows
private theorem box18909_9_gram181_left_eq : splitChild? row18909Orientation.signs box18909_9_gram181_run0 0 0 1 9 (68406775295099) false = box18909_9_gram181_left := by decide +kernel

private def box18909_9_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram181_run0 0 0 1 9 (68406775295099) true).map Grid.toRows)
private def box18909_9_gram181_right : Option (Grid 12) := box18909_9_gram181_rightRows.map Grid.ofRows
private theorem box18909_9_gram181_right_eq : splitChild? row18909Orientation.signs box18909_9_gram181_run0 0 0 1 9 (68406775295099) true = box18909_9_gram181_right := by decide +kernel

private def box18909_9_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram181_left.bind (run row18909Orientation.signs 32 0x21966195619492536472653264a172a1a6917691a49174916391a971a2519251534142312130321042962196a495a195619472937193645361525491539143917291a9719251))).map Grid.toRows)
private def box18909_9_gram182_run0 : Option (Grid 12) := box18909_9_gram182_run0Rows.map Grid.ofRows
private theorem box18909_9_gram182_run0_eq : (box18909_9_gram181_left.bind (run row18909Orientation.signs 32 0x21966195619492536472653264a172a1a6917691a49174916391a971a2519251534142312130321042962196a495a195619472937193645361525491539143917291a9719251)) = box18909_9_gram182_run0 := by decide +kernel

private def box18909_9_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram182_run0.bind (run row18909Orientation.signs 3 0x219661956194))).map Grid.toRows)
private def box18909_9_gram182_run32 : Option (Grid 12) := box18909_9_gram182_run32Rows.map Grid.ofRows
private theorem box18909_9_gram182_run32_eq : (box18909_9_gram182_run0.bind (run row18909Orientation.signs 3 0x219661956194)) = box18909_9_gram182_run32 := by decide +kernel

private theorem box18909_9_gram182_run : box18909_9_gram181_left.bind (run row18909Orientation.signs 35 0x21966195619492536472653264a172a1a6917691a49174916391a971a2519251534142312130321042962196a495a195619472937193645361525491539143917291a9719251) = box18909_9_gram182_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x21966195619492536472653264a172a1a6917691a49174916391a971a2519251534142312130321042962196a495a195619472937193645361525491539143917291a9719251 box18909_9_gram182_run0_eq (box18909_9_gram182_run32_eq)

def box18909_9_gram182 : Tree 12 := .close 35 0x21966195619492536472653264a172a1a6917691a49174916391a971a2519251534142312130321042962196a495a195619472937193645361525491539143917291a9719251
private theorem box18909_9_gram182_checked : box18909_9_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram181_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram182_run (by decide +kernel)

private def box18909_9_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram181_right.bind (run row18909Orientation.signs 15 0x916261526532659163912130321021966194645361526532549153914391))).map Grid.toRows)
private def box18909_9_gram183_run0 : Option (Grid 12) := box18909_9_gram183_run0Rows.map Grid.ofRows
private theorem box18909_9_gram183_run0_eq : (box18909_9_gram181_right.bind (run row18909Orientation.signs 15 0x916261526532659163912130321021966194645361526532549153914391)) = box18909_9_gram183_run0 := by decide +kernel

private theorem box18909_9_gram183_run : box18909_9_gram181_right.bind (run row18909Orientation.signs 15 0x916261526532659163912130321021966194645361526532549153914391) = box18909_9_gram183_run0 :=
  box18909_9_gram183_run0_eq

def box18909_9_gram183 : Tree 12 := .close 15 0x916261526532659163912130321021966194645361526532549153914391
private theorem box18909_9_gram183_checked : box18909_9_gram183.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram181_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram183_run (by decide +kernel)

def box18909_9_gram181 : Tree 12 := .split 24 0xa195a971a195a971a195a971a195a9716395a1956532a971a19565937253a97163904395a195a9757593925375919051 1 9 (68406775295099) box18909_9_gram182 box18909_9_gram183
private theorem box18909_9_gram181_checked : box18909_9_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram180_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram181_run box18909_9_gram181_left_eq box18909_9_gram181_right_eq box18909_9_gram182_checked box18909_9_gram183_checked

private def box18909_9_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram180_right.bind (run row18909Orientation.signs 17 0xa19576a1a971a195a971a195a971a19561526532a971639063954395a19565939051))).map Grid.toRows)
private def box18909_9_gram184_run0 : Option (Grid 12) := box18909_9_gram184_run0Rows.map Grid.ofRows
private theorem box18909_9_gram184_run0_eq : (box18909_9_gram180_right.bind (run row18909Orientation.signs 17 0xa19576a1a971a195a971a195a971a19561526532a971639063954395a19565939051)) = box18909_9_gram184_run0 := by decide +kernel

private theorem box18909_9_gram184_run : box18909_9_gram180_right.bind (run row18909Orientation.signs 17 0xa19576a1a971a195a971a195a971a19561526532a971639063954395a19565939051) = box18909_9_gram184_run0 :=
  box18909_9_gram184_run0_eq

private def box18909_9_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram184_run0 0 0 1 9 (68406775295099) false).map Grid.toRows)
private def box18909_9_gram184_left : Option (Grid 12) := box18909_9_gram184_leftRows.map Grid.ofRows
private theorem box18909_9_gram184_left_eq : splitChild? row18909Orientation.signs box18909_9_gram184_run0 0 0 1 9 (68406775295099) false = box18909_9_gram184_left := by decide +kernel

private def box18909_9_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram184_run0 0 0 1 9 (68406775295099) true).map Grid.toRows)
private def box18909_9_gram184_right : Option (Grid 12) := box18909_9_gram184_rightRows.map Grid.ofRows
private theorem box18909_9_gram184_right_eq : splitChild? row18909Orientation.signs box18909_9_gram184_run0 0 0 1 9 (68406775295099) true = box18909_9_gram184_right := by decide +kernel

private def box18909_9_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram184_left.bind (run row18909Orientation.signs 32 0x943292619251324142314321213032104296219692a5619464726152653272a17691a2917291a97164719251534142316390213032104296a1956475619475937193645392532153653275a172a176917491549153914391a971a2519031))).map Grid.toRows)
private def box18909_9_gram185_run0 : Option (Grid 12) := box18909_9_gram185_run0Rows.map Grid.ofRows
private theorem box18909_9_gram185_run0_eq : (box18909_9_gram184_left.bind (run row18909Orientation.signs 32 0x943292619251324142314321213032104296219692a5619464726152653272a17691a2917291a97164719251534142316390213032104296a1956475619475937193645392532153653275a172a176917491549153914391a971a2519031)) = box18909_9_gram185_run0 := by decide +kernel

private def box18909_9_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram185_run0.bind (run row18909Orientation.signs 15 0x943292619251324142314321213032104296219692a56194647261526532))).map Grid.toRows)
private def box18909_9_gram185_run32 : Option (Grid 12) := box18909_9_gram185_run32Rows.map Grid.ofRows
private theorem box18909_9_gram185_run32_eq : (box18909_9_gram185_run0.bind (run row18909Orientation.signs 15 0x943292619251324142314321213032104296219692a56194647261526532)) = box18909_9_gram185_run32 := by decide +kernel

private theorem box18909_9_gram185_run : box18909_9_gram184_left.bind (run row18909Orientation.signs 47 0x943292619251324142314321213032104296219692a5619464726152653272a17691a2917291a97164719251534142316390213032104296a1956475619475937193645392532153653275a172a176917491549153914391a971a2519031) = box18909_9_gram185_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x943292619251324142314321213032104296219692a5619464726152653272a17691a2917291a97164719251534142316390213032104296a1956475619475937193645392532153653275a172a176917491549153914391a971a2519031 box18909_9_gram185_run0_eq (box18909_9_gram185_run32_eq)

def box18909_9_gram185 : Tree 12 := .close 47 0x943292619251324142314321213032104296219692a5619464726152653272a17691a2917291a97164719251534142316390213032104296a1956475619475937193645392532153653275a172a176917491549153914391a971a2519031
private theorem box18909_9_gram185_checked : box18909_9_gram185.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram184_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram185_run (by decide +kernel)

private def box18909_9_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram184_right.bind (run row18909Orientation.signs 22 0x6052659160316321502121303210219663956195619464536152653263916390619464539253549143919051))).map Grid.toRows)
private def box18909_9_gram186_run0 : Option (Grid 12) := box18909_9_gram186_run0Rows.map Grid.ofRows
private theorem box18909_9_gram186_run0_eq : (box18909_9_gram184_right.bind (run row18909Orientation.signs 22 0x6052659160316321502121303210219663956195619464536152653263916390619464539253549143919051)) = box18909_9_gram186_run0 := by decide +kernel

private theorem box18909_9_gram186_run : box18909_9_gram184_right.bind (run row18909Orientation.signs 22 0x6052659160316321502121303210219663956195619464536152653263916390619464539253549143919051) = box18909_9_gram186_run0 :=
  box18909_9_gram186_run0_eq

def box18909_9_gram186 : Tree 12 := .close 22 0x6052659160316321502121303210219663956195619464536152653263916390619464539253549143919051
private theorem box18909_9_gram186_checked : box18909_9_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram184_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram186_run (by decide +kernel)

def box18909_9_gram184 : Tree 12 := .split 17 0xa19576a1a971a195a971a195a971a19561526532a971639063954395a19565939051 1 9 (68406775295099) box18909_9_gram185 box18909_9_gram186
private theorem box18909_9_gram184_checked : box18909_9_gram184.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram180_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram184_run box18909_9_gram184_left_eq box18909_9_gram184_right_eq box18909_9_gram185_checked box18909_9_gram186_checked

def box18909_9_gram180 : Tree 12 := .split 2 0x71936390 5 9 (80018685767666) box18909_9_gram181 box18909_9_gram184
private theorem box18909_9_gram180_checked : box18909_9_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram176_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram180_run box18909_9_gram180_left_eq box18909_9_gram180_right_eq box18909_9_gram181_checked box18909_9_gram184_checked

def box18909_9_gram176 : Tree 12 := .split 2 0x54919051 3 9 (-92379220116637) box18909_9_gram177 box18909_9_gram180
private theorem box18909_9_gram176_checked : box18909_9_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram164_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram176_run box18909_9_gram176_left_eq box18909_9_gram176_right_eq box18909_9_gram177_checked box18909_9_gram180_checked

def box18909_9_gram164 : Tree 12 := .split 1 0x9051 1 9 (53376985817371) box18909_9_gram165 box18909_9_gram176
theorem box18909_9_gram164_checked : box18909_9_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram163_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram164_run box18909_9_gram164_left_eq box18909_9_gram164_right_eq box18909_9_gram165_checked box18909_9_gram176_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
