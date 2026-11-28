module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram3071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3051_right.bind (run row27686Orientation.signs 8 0x21303210213050733271705197317531))).map Grid.toRows)
private def box27686_31_gram3071_run0 : Option (Grid 12) := box27686_31_gram3071_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3071_run0_eq : (box27686_31_gram3051_right.bind (run row27686Orientation.signs 8 0x21303210213050733271705197317531)) = box27686_31_gram3071_run0 := by decide +kernel

private theorem box27686_31_gram3071_run : box27686_31_gram3051_right.bind (run row27686Orientation.signs 8 0x21303210213050733271705197317531) = box27686_31_gram3071_run0 :=
  box27686_31_gram3071_run0_eq

private def box27686_31_gram3071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3071_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram3071_left : Option (Grid 12) := box27686_31_gram3071_leftRows.map Grid.ofRows
private theorem box27686_31_gram3071_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3071_run0 0 0 1 10 (131267027983804) false = box27686_31_gram3071_left := by decide +kernel

private def box27686_31_gram3071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3071_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram3071_right : Option (Grid 12) := box27686_31_gram3071_rightRows.map Grid.ofRows
private theorem box27686_31_gram3071_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3071_run0 0 0 1 10 (131267027983804) true = box27686_31_gram3071_right := by decide +kernel

private theorem box27686_31_gram3072_run : box27686_31_gram3071_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3071_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3071_left

private def box27686_31_gram3072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3071_left 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram3072_left : Option (Grid 12) := box27686_31_gram3072_leftRows.map Grid.ofRows
private theorem box27686_31_gram3072_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3071_left 0 0 1 7 (-84797596348971) false = box27686_31_gram3072_left := by decide +kernel

private def box27686_31_gram3072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3071_left 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram3072_right : Option (Grid 12) := box27686_31_gram3072_rightRows.map Grid.ofRows
private theorem box27686_31_gram3072_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3071_left 0 0 1 7 (-84797596348971) true = box27686_31_gram3072_right := by decide +kernel

private def box27686_31_gram3073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3072_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_31_gram3073_run0 : Option (Grid 12) := box27686_31_gram3073_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3073_run0_eq : (box27686_31_gram3072_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_31_gram3073_run0 := by decide +kernel

private theorem box27686_31_gram3073_run : box27686_31_gram3072_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_31_gram3073_run0 :=
  box27686_31_gram3073_run0_eq

def box27686_31_gram3073 : Tree 12 := .close 2 0x71a57531
private theorem box27686_31_gram3073_checked : box27686_31_gram3073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3072_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3073_run (by decide +kernel)

private def box27686_31_gram3074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3072_right.bind (run row27686Orientation.signs 32 0x807387a0807387a080736320602198a087a0a940807376536372615295719740213087a35273765391436372a3514351a05150314031327054715371705175a1a471637143717031))).map Grid.toRows)
private def box27686_31_gram3074_run0 : Option (Grid 12) := box27686_31_gram3074_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3074_run0_eq : (box27686_31_gram3072_right.bind (run row27686Orientation.signs 32 0x807387a0807387a080736320602198a087a0a940807376536372615295719740213087a35273765391436372a3514351a05150314031327054715371705175a1a471637143717031)) = box27686_31_gram3074_run0 := by decide +kernel

private def box27686_31_gram3074_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3074_run0.bind (run row27686Orientation.signs 4 0x807387a0807387a0))).map Grid.toRows)
private def box27686_31_gram3074_run32 : Option (Grid 12) := box27686_31_gram3074_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3074_run32_eq : (box27686_31_gram3074_run0.bind (run row27686Orientation.signs 4 0x807387a0807387a0)) = box27686_31_gram3074_run32 := by decide +kernel

private theorem box27686_31_gram3074_run : box27686_31_gram3072_right.bind (run row27686Orientation.signs 36 0x807387a0807387a080736320602198a087a0a940807376536372615295719740213087a35273765391436372a3514351a05150314031327054715371705175a1a471637143717031) = box27686_31_gram3074_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x807387a0807387a080736320602198a087a0a940807376536372615295719740213087a35273765391436372a3514351a05150314031327054715371705175a1a471637143717031 box27686_31_gram3074_run0_eq (box27686_31_gram3074_run32_eq)

private def box27686_31_gram3074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3074_run32 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram3074_left : Option (Grid 12) := box27686_31_gram3074_leftRows.map Grid.ofRows
private theorem box27686_31_gram3074_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3074_run32 0 0 3 7 (86676767153146) false = box27686_31_gram3074_left := by decide +kernel

private def box27686_31_gram3074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3074_run32 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram3074_right : Option (Grid 12) := box27686_31_gram3074_rightRows.map Grid.ofRows
private theorem box27686_31_gram3074_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3074_run32 0 0 3 7 (86676767153146) true = box27686_31_gram3074_right := by decide +kernel

private def box27686_31_gram3075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3074_left.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b996b89675617580738621762187a084a0984097402130617582738073615287414031762187a084a03270213084938193a2735273a0738073954391437632a3714371703187a03270))).map Grid.toRows)
private def box27686_31_gram3075_run0 : Option (Grid 12) := box27686_31_gram3075_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3075_run0_eq : (box27686_31_gram3074_left.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b996b89675617580738621762187a084a0984097402130617582738073615287414031762187a084a03270213084938193a2735273a0738073954391437632a3714371703187a03270)) = box27686_31_gram3075_run0 := by decide +kernel

private def box27686_31_gram3075_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3075_run0.bind (run row27686Orientation.signs 11 0x98b696758621762182a0984086b996b8967561758073))).map Grid.toRows)
private def box27686_31_gram3075_run32 : Option (Grid 12) := box27686_31_gram3075_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3075_run32_eq : (box27686_31_gram3075_run0.bind (run row27686Orientation.signs 11 0x98b696758621762182a0984086b996b8967561758073)) = box27686_31_gram3075_run32 := by decide +kernel

private theorem box27686_31_gram3075_run : box27686_31_gram3074_left.bind (run row27686Orientation.signs 43 0x98b696758621762182a0984086b996b89675617580738621762187a084a0984097402130617582738073615287414031762187a084a03270213084938193a2735273a0738073954391437632a3714371703187a03270) = box27686_31_gram3075_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b696758621762182a0984086b996b89675617580738621762187a084a0984097402130617582738073615287414031762187a084a03270213084938193a2735273a0738073954391437632a3714371703187a03270 box27686_31_gram3075_run0_eq (box27686_31_gram3075_run32_eq)

def box27686_31_gram3075 : Tree 12 := .close 43 0x98b696758621762182a0984086b996b89675617580738621762187a084a0984097402130617582738073615287414031762187a084a03270213084938193a2735273a0738073954391437632a3714371703187a03270
private theorem box27686_31_gram3075_checked : box27686_31_gram3075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3074_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3075_run (by decide +kernel)

private def box27686_31_gram3076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3074_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b89675617598a3a0738073984395439571a27154318621762187a084a082a03270a94097402130a375617584938193a983a273a0738073914361527632a371637153714371527132717531703187a0))).map Grid.toRows)
private def box27686_31_gram3076_run0 : Option (Grid 12) := box27686_31_gram3076_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3076_run0_eq : (box27686_31_gram3074_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b89675617598a3a0738073984395439571a27154318621762187a084a082a03270a94097402130a375617584938193a983a273a0738073914361527632a371637153714371527132717531703187a0)) = box27686_31_gram3076_run0 := by decide +kernel

private def box27686_31_gram3076_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3076_run0.bind (run row27686Orientation.signs 12 0x862182a0213086b996b89675617598a3a073807398439543))).map Grid.toRows)
private def box27686_31_gram3076_run32 : Option (Grid 12) := box27686_31_gram3076_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3076_run32_eq : (box27686_31_gram3076_run0.bind (run row27686Orientation.signs 12 0x862182a0213086b996b89675617598a3a073807398439543)) = box27686_31_gram3076_run32 := by decide +kernel

private theorem box27686_31_gram3076_run : box27686_31_gram3074_right.bind (run row27686Orientation.signs 44 0x862182a0213086b996b89675617598a3a0738073984395439571a27154318621762187a084a082a03270a94097402130a375617584938193a983a273a0738073914361527632a371637153714371527132717531703187a0) = box27686_31_gram3076_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x862182a0213086b996b89675617598a3a0738073984395439571a27154318621762187a084a082a03270a94097402130a375617584938193a983a273a0738073914361527632a371637153714371527132717531703187a0 box27686_31_gram3076_run0_eq (box27686_31_gram3076_run32_eq)

def box27686_31_gram3076 : Tree 12 := .close 44 0x862182a0213086b996b89675617598a3a0738073984395439571a27154318621762187a084a082a03270a94097402130a375617584938193a983a273a0738073914361527632a371637153714371527132717531703187a0
private theorem box27686_31_gram3076_checked : box27686_31_gram3076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3074_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3076_run (by decide +kernel)

def box27686_31_gram3074 : Tree 12 := .split 36 0x807387a0807387a080736320602198a087a0a940807376536372615295719740213087a35273765391436372a3514351a05150314031327054715371705175a1a471637143717031 3 7 (86676767153146) box27686_31_gram3075 box27686_31_gram3076
private theorem box27686_31_gram3074_checked : box27686_31_gram3074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3072_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3074_run box27686_31_gram3074_left_eq box27686_31_gram3074_right_eq box27686_31_gram3075_checked box27686_31_gram3076_checked

def box27686_31_gram3072 : Tree 12 := .split 0 0x0 1 7 (-84797596348971) box27686_31_gram3073 box27686_31_gram3074
private theorem box27686_31_gram3072_checked : box27686_31_gram3072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3071_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3072_run box27686_31_gram3072_left_eq box27686_31_gram3072_right_eq box27686_31_gram3073_checked box27686_31_gram3074_checked

private def box27686_31_gram3077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3071_right.bind (run row27686Orientation.signs 11 0x632043a7a3514351602184a787a175a154a1a471a051))).map Grid.toRows)
private def box27686_31_gram3077_run0 : Option (Grid 12) := box27686_31_gram3077_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3077_run0_eq : (box27686_31_gram3071_right.bind (run row27686Orientation.signs 11 0x632043a7a3514351602184a787a175a154a1a471a051)) = box27686_31_gram3077_run0 := by decide +kernel

private theorem box27686_31_gram3077_run : box27686_31_gram3071_right.bind (run row27686Orientation.signs 11 0x632043a7a3514351602184a787a175a154a1a471a051) = box27686_31_gram3077_run0 :=
  box27686_31_gram3077_run0_eq

private def box27686_31_gram3077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3077_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram3077_left : Option (Grid 12) := box27686_31_gram3077_leftRows.map Grid.ofRows
private theorem box27686_31_gram3077_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3077_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram3077_left := by decide +kernel

private def box27686_31_gram3077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3077_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram3077_right : Option (Grid 12) := box27686_31_gram3077_rightRows.map Grid.ofRows
private theorem box27686_31_gram3077_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3077_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram3077_right := by decide +kernel

private def box27686_31_gram3078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3077_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_31_gram3078_run0 : Option (Grid 12) := box27686_31_gram3078_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3078_run0_eq : (box27686_31_gram3077_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_31_gram3078_run0 := by decide +kernel

private theorem box27686_31_gram3078_run : box27686_31_gram3077_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_31_gram3078_run0 :=
  box27686_31_gram3078_run0_eq

def box27686_31_gram3078 : Tree 12 := .close 2 0xa7517531
private theorem box27686_31_gram3078_checked : box27686_31_gram3078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3077_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3078_run (by decide +kernel)

private def box27686_31_gram3079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3077_right.bind (run row27686Orientation.signs 32 0x96b898b6984396718621762184a082a086b996b896756175819380739843954391438621762187a084a082a0974086b943a796756175819380739843954391439571a45154314031762184a098409740213084a743a7617587a380a38493a27361527632a451a3514351a05154315031403132709840213043a7a375527376539143637254715371a4514351705154315031403184a0327043a7a0738073765375a154a1a471a37163715371705170314031))).map Grid.toRows)
private def box27686_31_gram3079_run0 : Option (Grid 12) := box27686_31_gram3079_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3079_run0_eq : (box27686_31_gram3077_right.bind (run row27686Orientation.signs 32 0x96b898b6984396718621762184a082a086b996b896756175819380739843954391438621762187a084a082a0974086b943a796756175819380739843954391439571a45154314031762184a098409740213084a743a7617587a380a38493a27361527632a451a3514351a05154315031403132709840213043a7a375527376539143637254715371a4514351705154315031403184a0327043a7a0738073765375a154a1a471a37163715371705170314031)) = box27686_31_gram3079_run0 := by decide +kernel

private def box27686_31_gram3079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3079_run0.bind (run row27686Orientation.signs 32 0x96b898b6984396718621762184a082a086b996b896756175819380739843954391438621762187a084a082a0974086b943a796756175819380739843954391439571a45154314031762184a098409740213084a743a7617587a380a38493a27361527632a451a3514351a051543150314031))).map Grid.toRows)
private def box27686_31_gram3079_run32 : Option (Grid 12) := box27686_31_gram3079_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3079_run32_eq : (box27686_31_gram3079_run0.bind (run row27686Orientation.signs 32 0x96b898b6984396718621762184a082a086b996b896756175819380739843954391438621762187a084a082a0974086b943a796756175819380739843954391439571a45154314031762184a098409740213084a743a7617587a380a38493a27361527632a451a3514351a051543150314031)) = box27686_31_gram3079_run32 := by decide +kernel

private def box27686_31_gram3079_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3079_run32.bind (run row27686Orientation.signs 25 0x96b898b6984396718621762184a082a086b996b896756175819380739843954391438621762187a084a082a0974086b943a7))).map Grid.toRows)
private def box27686_31_gram3079_run64 : Option (Grid 12) := box27686_31_gram3079_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3079_run64_eq : (box27686_31_gram3079_run32.bind (run row27686Orientation.signs 25 0x96b898b6984396718621762184a082a086b996b896756175819380739843954391438621762187a084a082a0974086b943a7)) = box27686_31_gram3079_run64 := by decide +kernel

private theorem box27686_31_gram3079_run : box27686_31_gram3077_right.bind (run row27686Orientation.signs 89 0x96b898b6984396718621762184a082a086b996b896756175819380739843954391438621762187a084a082a0974086b943a796756175819380739843954391439571a45154314031762184a098409740213084a743a7617587a380a38493a27361527632a451a3514351a05154315031403132709840213043a7a375527376539143637254715371a4514351705154315031403184a0327043a7a0738073765375a154a1a471a37163715371705170314031) = box27686_31_gram3079_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x96b898b6984396718621762184a082a086b996b896756175819380739843954391438621762187a084a082a0974086b943a796756175819380739843954391439571a45154314031762184a098409740213084a743a7617587a380a38493a27361527632a451a3514351a05154315031403132709840213043a7a375527376539143637254715371a4514351705154315031403184a0327043a7a0738073765375a154a1a471a37163715371705170314031 box27686_31_gram3079_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x96b898b6984396718621762184a082a086b996b896756175819380739843954391438621762187a084a082a0974086b943a796756175819380739843954391439571a45154314031762184a098409740213084a743a7617587a380a38493a27361527632a451a3514351a051543150314031 box27686_31_gram3079_run32_eq (box27686_31_gram3079_run64_eq))

def box27686_31_gram3079 : Tree 12 := .close 89 0x96b898b6984396718621762184a082a086b996b896756175819380739843954391438621762187a084a082a0974086b943a796756175819380739843954391439571a45154314031762184a098409740213084a743a7617587a380a38493a27361527632a451a3514351a05154315031403132709840213043a7a375527376539143637254715371a4514351705154315031403184a0327043a7a0738073765375a154a1a471a37163715371705170314031
private theorem box27686_31_gram3079_checked : box27686_31_gram3079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3077_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3079_run (by decide +kernel)

def box27686_31_gram3077 : Tree 12 := .split 11 0x632043a7a3514351602184a787a175a154a1a471a051 1 7 (-84797596348971) box27686_31_gram3078 box27686_31_gram3079
private theorem box27686_31_gram3077_checked : box27686_31_gram3077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3071_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3077_run box27686_31_gram3077_left_eq box27686_31_gram3077_right_eq box27686_31_gram3078_checked box27686_31_gram3079_checked

def box27686_31_gram3071 : Tree 12 := .split 8 0x21303210213050733271705197317531 1 10 (131267027983804) box27686_31_gram3072 box27686_31_gram3077
theorem box27686_31_gram3071_checked : box27686_31_gram3071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3051_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3071_run box27686_31_gram3071_left_eq box27686_31_gram3071_right_eq box27686_31_gram3072_checked box27686_31_gram3077_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
