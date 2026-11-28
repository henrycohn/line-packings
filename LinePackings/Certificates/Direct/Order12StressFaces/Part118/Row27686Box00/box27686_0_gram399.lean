module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_0_gram399_run : box27686_0_gram398_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram398_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram398_left

private def box27686_0_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram398_left 0 0 3 7 (82405307794004) false).map Grid.toRows)
private def box27686_0_gram399_left : Option (Grid 12) := box27686_0_gram399_leftRows.map Grid.ofRows
private theorem box27686_0_gram399_left_eq : splitChild? row27686Orientation.signs box27686_0_gram398_left 0 0 3 7 (82405307794004) false = box27686_0_gram399_left := by decide +kernel

private def box27686_0_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram398_left 0 0 3 7 (82405307794004) true).map Grid.toRows)
private def box27686_0_gram399_right : Option (Grid 12) := box27686_0_gram399_rightRows.map Grid.ofRows
private theorem box27686_0_gram399_right_eq : splitChild? row27686Orientation.signs box27686_0_gram398_left 0 0 3 7 (82405307794004) true = box27686_0_gram399_right := by decide +kernel

private theorem box27686_0_gram400_run : box27686_0_gram399_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram399_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram399_left

private def box27686_0_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram399_left 0 0 1 7 (-37405218451169) false).map Grid.toRows)
private def box27686_0_gram400_left : Option (Grid 12) := box27686_0_gram400_leftRows.map Grid.ofRows
private theorem box27686_0_gram400_left_eq : splitChild? row27686Orientation.signs box27686_0_gram399_left 0 0 1 7 (-37405218451169) false = box27686_0_gram400_left := by decide +kernel

private def box27686_0_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram399_left 0 0 1 7 (-37405218451169) true).map Grid.toRows)
private def box27686_0_gram400_right : Option (Grid 12) := box27686_0_gram400_rightRows.map Grid.ofRows
private theorem box27686_0_gram400_right_eq : splitChild? row27686Orientation.signs box27686_0_gram399_left 0 0 1 7 (-37405218451169) true = box27686_0_gram400_right := by decide +kernel

private def box27686_0_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram400_left.bind (run row27686Orientation.signs 12 0xa187817487418490984084a78493807387a1a47143717031))).map Grid.toRows)
private def box27686_0_gram401_run0 : Option (Grid 12) := box27686_0_gram401_run0Rows.map Grid.ofRows
private theorem box27686_0_gram401_run0_eq : (box27686_0_gram400_left.bind (run row27686Orientation.signs 12 0xa187817487418490984084a78493807387a1a47143717031)) = box27686_0_gram401_run0 := by decide +kernel

private theorem box27686_0_gram401_run : box27686_0_gram400_left.bind (run row27686Orientation.signs 12 0xa187817487418490984084a78493807387a1a47143717031) = box27686_0_gram401_run0 :=
  box27686_0_gram401_run0_eq

def box27686_0_gram401 : Tree 12 := .close 12 0xa187817487418490984084a78493807387a1a47143717031
private theorem box27686_0_gram401_checked : box27686_0_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram400_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram401_run (by decide +kernel)

private def box27686_0_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram400_right.bind (run row27686Orientation.signs 7 0x7032213032102173213032102173))).map Grid.toRows)
private def box27686_0_gram402_run0 : Option (Grid 12) := box27686_0_gram402_run0Rows.map Grid.ofRows
private theorem box27686_0_gram402_run0_eq : (box27686_0_gram400_right.bind (run row27686Orientation.signs 7 0x7032213032102173213032102173)) = box27686_0_gram402_run0 := by decide +kernel

private theorem box27686_0_gram402_run : box27686_0_gram400_right.bind (run row27686Orientation.signs 7 0x7032213032102173213032102173) = box27686_0_gram402_run0 :=
  box27686_0_gram402_run0_eq

private def box27686_0_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram402_run0 0 0 1 10 (37405218451168) false).map Grid.toRows)
private def box27686_0_gram402_left : Option (Grid 12) := box27686_0_gram402_leftRows.map Grid.ofRows
private theorem box27686_0_gram402_left_eq : splitChild? row27686Orientation.signs box27686_0_gram402_run0 0 0 1 10 (37405218451168) false = box27686_0_gram402_left := by decide +kernel

private def box27686_0_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram402_run0 0 0 1 10 (37405218451168) true).map Grid.toRows)
private def box27686_0_gram402_right : Option (Grid 12) := box27686_0_gram402_rightRows.map Grid.ofRows
private theorem box27686_0_gram402_right_eq : splitChild? row27686Orientation.signs box27686_0_gram402_run0 0 0 1 10 (37405218451168) true = box27686_0_gram402_right := by decide +kernel

private def box27686_0_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram402_left.bind (run row27686Orientation.signs 21 0x84909840408184906372408184909840817380737653637287a184a1b3a884a7817387a175a1a471a371))).map Grid.toRows)
private def box27686_0_gram403_run0 : Option (Grid 12) := box27686_0_gram403_run0Rows.map Grid.ofRows
private theorem box27686_0_gram403_run0_eq : (box27686_0_gram402_left.bind (run row27686Orientation.signs 21 0x84909840408184906372408184909840817380737653637287a184a1b3a884a7817387a175a1a471a371)) = box27686_0_gram403_run0 := by decide +kernel

private theorem box27686_0_gram403_run : box27686_0_gram402_left.bind (run row27686Orientation.signs 21 0x84909840408184906372408184909840817380737653637287a184a1b3a884a7817387a175a1a471a371) = box27686_0_gram403_run0 :=
  box27686_0_gram403_run0_eq

private def box27686_0_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram403_run0 0 0 3 7 (70248578464206) false).map Grid.toRows)
private def box27686_0_gram403_left : Option (Grid 12) := box27686_0_gram403_leftRows.map Grid.ofRows
private theorem box27686_0_gram403_left_eq : splitChild? row27686Orientation.signs box27686_0_gram403_run0 0 0 3 7 (70248578464206) false = box27686_0_gram403_left := by decide +kernel

private def box27686_0_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram403_run0 0 0 3 7 (70248578464206) true).map Grid.toRows)
private def box27686_0_gram403_right : Option (Grid 12) := box27686_0_gram403_rightRows.map Grid.ofRows
private theorem box27686_0_gram403_right_eq : splitChild? row27686Orientation.signs box27686_0_gram403_run0 0 0 3 7 (70248578464206) true = box27686_0_gram403_right := by decide +kernel

private def box27686_0_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram403_left.bind (run row27686Orientation.signs 32 0x32103287218782b6719491749783b283827387a191809840864021303210b3a8ba8764a581738073a65363726072703287a184a154a1b781a48140818490984021303210b184b783b18381732173807376537032a3717031))).map Grid.toRows)
private def box27686_0_gram404_run0 : Option (Grid 12) := box27686_0_gram404_run0Rows.map Grid.ofRows
private theorem box27686_0_gram404_run0_eq : (box27686_0_gram403_left.bind (run row27686Orientation.signs 32 0x32103287218782b6719491749783b283827387a191809840864021303210b3a8ba8764a581738073a65363726072703287a184a154a1b781a48140818490984021303210b184b783b18381732173807376537032a3717031)) = box27686_0_gram404_run0 := by decide +kernel

private def box27686_0_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram404_run0.bind (run row27686Orientation.signs 12 0x32103287218782b6719491749783b283827387a191809840))).map Grid.toRows)
private def box27686_0_gram404_run32 : Option (Grid 12) := box27686_0_gram404_run32Rows.map Grid.ofRows
private theorem box27686_0_gram404_run32_eq : (box27686_0_gram404_run0.bind (run row27686Orientation.signs 12 0x32103287218782b6719491749783b283827387a191809840)) = box27686_0_gram404_run32 := by decide +kernel

private theorem box27686_0_gram404_run : box27686_0_gram403_left.bind (run row27686Orientation.signs 44 0x32103287218782b6719491749783b283827387a191809840864021303210b3a8ba8764a581738073a65363726072703287a184a154a1b781a48140818490984021303210b184b783b18381732173807376537032a3717031) = box27686_0_gram404_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x32103287218782b6719491749783b283827387a191809840864021303210b3a8ba8764a581738073a65363726072703287a184a154a1b781a48140818490984021303210b184b783b18381732173807376537032a3717031 box27686_0_gram404_run0_eq (box27686_0_gram404_run32_eq)

def box27686_0_gram404 : Tree 12 := .close 44 0x32103287218782b6719491749783b283827387a191809840864021303210b3a8ba8764a581738073a65363726072703287a184a154a1b781a48140818490984021303210b184b783b18381732173807376537032a3717031
private theorem box27686_0_gram404_checked : box27686_0_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram403_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram404_run (by decide +kernel)

private def box27686_0_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram403_right.bind (run row27686Orientation.signs 32 0x82b6b276867363727632b78132106387b184b183827381736372763284902130321063b996b8b3a84081984086402130321064a5b7838073a6536372607287a184a154a1a481408184908173217380737653a3717031))).map Grid.toRows)
private def box27686_0_gram405_run0 : Option (Grid 12) := box27686_0_gram405_run0Rows.map Grid.ofRows
private theorem box27686_0_gram405_run0_eq : (box27686_0_gram403_right.bind (run row27686Orientation.signs 32 0x82b6b276867363727632b78132106387b184b183827381736372763284902130321063b996b8b3a84081984086402130321064a5b7838073a6536372607287a184a154a1a481408184908173217380737653a3717031)) = box27686_0_gram405_run0 := by decide +kernel

private def box27686_0_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram405_run0.bind (run row27686Orientation.signs 11 0x82b6b276867363727632b78132106387b184b1838273))).map Grid.toRows)
private def box27686_0_gram405_run32 : Option (Grid 12) := box27686_0_gram405_run32Rows.map Grid.ofRows
private theorem box27686_0_gram405_run32_eq : (box27686_0_gram405_run0.bind (run row27686Orientation.signs 11 0x82b6b276867363727632b78132106387b184b1838273)) = box27686_0_gram405_run32 := by decide +kernel

private theorem box27686_0_gram405_run : box27686_0_gram403_right.bind (run row27686Orientation.signs 43 0x82b6b276867363727632b78132106387b184b183827381736372763284902130321063b996b8b3a84081984086402130321064a5b7838073a6536372607287a184a154a1a481408184908173217380737653a3717031) = box27686_0_gram405_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x82b6b276867363727632b78132106387b184b183827381736372763284902130321063b996b8b3a84081984086402130321064a5b7838073a6536372607287a184a154a1a481408184908173217380737653a3717031 box27686_0_gram405_run0_eq (box27686_0_gram405_run32_eq)

def box27686_0_gram405 : Tree 12 := .close 43 0x82b6b276867363727632b78132106387b184b183827381736372763284902130321063b996b8b3a84081984086402130321064a5b7838073a6536372607287a184a154a1a481408184908173217380737653a3717031
private theorem box27686_0_gram405_checked : box27686_0_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram403_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram405_run (by decide +kernel)

def box27686_0_gram403 : Tree 12 := .split 21 0x84909840408184906372408184909840817380737653637287a184a1b3a884a7817387a175a1a471a371 3 7 (70248578464206) box27686_0_gram404 box27686_0_gram405
private theorem box27686_0_gram403_checked : box27686_0_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram402_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram403_run box27686_0_gram403_left_eq box27686_0_gram403_right_eq box27686_0_gram404_checked box27686_0_gram405_checked

private def box27686_0_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram402_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_0_gram406_run0 : Option (Grid 12) := box27686_0_gram406_run0Rows.map Grid.ofRows
private theorem box27686_0_gram406_run0_eq : (box27686_0_gram402_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_0_gram406_run0 := by decide +kernel

private theorem box27686_0_gram406_run : box27686_0_gram402_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_0_gram406_run0 :=
  box27686_0_gram406_run0_eq

private def box27686_0_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram406_run0 0 0 3 7 (70248578464206) false).map Grid.toRows)
private def box27686_0_gram406_left : Option (Grid 12) := box27686_0_gram406_leftRows.map Grid.ofRows
private theorem box27686_0_gram406_left_eq : splitChild? row27686Orientation.signs box27686_0_gram406_run0 0 0 3 7 (70248578464206) false = box27686_0_gram406_left := by decide +kernel

private def box27686_0_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram406_run0 0 0 3 7 (70248578464206) true).map Grid.toRows)
private def box27686_0_gram406_right : Option (Grid 12) := box27686_0_gram406_rightRows.map Grid.ofRows
private theorem box27686_0_gram406_right_eq : splitChild? row27686Orientation.signs box27686_0_gram406_run0 0 0 3 7 (70248578464206) true = box27686_0_gram406_right := by decide +kernel

private def box27686_0_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram406_left.bind (run row27686Orientation.signs 16 0x849098302130321084a78273807376536372703287a181737653637287a12173))).map Grid.toRows)
private def box27686_0_gram407_run0 : Option (Grid 12) := box27686_0_gram407_run0Rows.map Grid.ofRows
private theorem box27686_0_gram407_run0_eq : (box27686_0_gram406_left.bind (run row27686Orientation.signs 16 0x849098302130321084a78273807376536372703287a181737653637287a12173)) = box27686_0_gram407_run0 := by decide +kernel

private theorem box27686_0_gram407_run : box27686_0_gram406_left.bind (run row27686Orientation.signs 16 0x849098302130321084a78273807376536372703287a181737653637287a12173) = box27686_0_gram407_run0 :=
  box27686_0_gram407_run0_eq

private def box27686_0_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram407_run0 0 0 1 7 (-25507548262540) false).map Grid.toRows)
private def box27686_0_gram407_left : Option (Grid 12) := box27686_0_gram407_leftRows.map Grid.ofRows
private theorem box27686_0_gram407_left_eq : splitChild? row27686Orientation.signs box27686_0_gram407_run0 0 0 1 7 (-25507548262540) false = box27686_0_gram407_left := by decide +kernel

private def box27686_0_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram407_run0 0 0 1 7 (-25507548262540) true).map Grid.toRows)
private def box27686_0_gram407_right : Option (Grid 12) := box27686_0_gram407_rightRows.map Grid.ofRows
private theorem box27686_0_gram407_right_eq : splitChild? row27686Orientation.signs box27686_0_gram407_run0 0 0 1 7 (-25507548262540) true = box27686_0_gram407_right := by decide +kernel

private def box27686_0_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram407_left.bind (run row27686Orientation.signs 11 0x8174849387a14371438771848174817387a184a1a471))).map Grid.toRows)
private def box27686_0_gram408_run0 : Option (Grid 12) := box27686_0_gram408_run0Rows.map Grid.ofRows
private theorem box27686_0_gram408_run0_eq : (box27686_0_gram407_left.bind (run row27686Orientation.signs 11 0x8174849387a14371438771848174817387a184a1a471)) = box27686_0_gram408_run0 := by decide +kernel

private theorem box27686_0_gram408_run : box27686_0_gram407_left.bind (run row27686Orientation.signs 11 0x8174849387a14371438771848174817387a184a1a471) = box27686_0_gram408_run0 :=
  box27686_0_gram408_run0_eq

def box27686_0_gram408 : Tree 12 := .close 11 0x8174849387a14371438771848174817387a184a1a471
private theorem box27686_0_gram408_checked : box27686_0_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram407_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram408_run (by decide +kernel)

private def box27686_0_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram407_right.bind (run row27686Orientation.signs 32 0x65325321321063a8528686a5826521655273a65361828672635285715371827121306320321061a5a6858265857352738173217376538672607275a18571a37153717031))).map Grid.toRows)
private def box27686_0_gram409_run0 : Option (Grid 12) := box27686_0_gram409_run0Rows.map Grid.ofRows
private theorem box27686_0_gram409_run0_eq : (box27686_0_gram407_right.bind (run row27686Orientation.signs 32 0x65325321321063a8528686a5826521655273a65361828672635285715371827121306320321061a5a6858265857352738173217376538672607275a18571a37153717031)) = box27686_0_gram409_run0 := by decide +kernel

private def box27686_0_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram409_run0.bind (run row27686Orientation.signs 2 0x65325321))).map Grid.toRows)
private def box27686_0_gram409_run32 : Option (Grid 12) := box27686_0_gram409_run32Rows.map Grid.ofRows
private theorem box27686_0_gram409_run32_eq : (box27686_0_gram409_run0.bind (run row27686Orientation.signs 2 0x65325321)) = box27686_0_gram409_run32 := by decide +kernel

private theorem box27686_0_gram409_run : box27686_0_gram407_right.bind (run row27686Orientation.signs 34 0x65325321321063a8528686a5826521655273a65361828672635285715371827121306320321061a5a6858265857352738173217376538672607275a18571a37153717031) = box27686_0_gram409_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x65325321321063a8528686a5826521655273a65361828672635285715371827121306320321061a5a6858265857352738173217376538672607275a18571a37153717031 box27686_0_gram409_run0_eq (box27686_0_gram409_run32_eq)

def box27686_0_gram409 : Tree 12 := .close 34 0x65325321321063a8528686a5826521655273a65361828672635285715371827121306320321061a5a6858265857352738173217376538672607275a18571a37153717031
private theorem box27686_0_gram409_checked : box27686_0_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram407_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram409_run (by decide +kernel)

def box27686_0_gram407 : Tree 12 := .split 16 0x849098302130321084a78273807376536372703287a181737653637287a12173 1 7 (-25507548262540) box27686_0_gram408 box27686_0_gram409
private theorem box27686_0_gram407_checked : box27686_0_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram406_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram407_run box27686_0_gram407_left_eq box27686_0_gram407_right_eq box27686_0_gram408_checked box27686_0_gram409_checked

private def box27686_0_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram406_right.bind (run row27686Orientation.signs 3 0x9830807387a1))).map Grid.toRows)
private def box27686_0_gram410_run0 : Option (Grid 12) := box27686_0_gram410_run0Rows.map Grid.ofRows
private theorem box27686_0_gram410_run0_eq : (box27686_0_gram406_right.bind (run row27686Orientation.signs 3 0x9830807387a1)) = box27686_0_gram410_run0 := by decide +kernel

private theorem box27686_0_gram410_run : box27686_0_gram406_right.bind (run row27686Orientation.signs 3 0x9830807387a1) = box27686_0_gram410_run0 :=
  box27686_0_gram410_run0_eq

private def box27686_0_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram410_run0 0 0 1 7 (-25507548262540) false).map Grid.toRows)
private def box27686_0_gram410_left : Option (Grid 12) := box27686_0_gram410_leftRows.map Grid.ofRows
private theorem box27686_0_gram410_left_eq : splitChild? row27686Orientation.signs box27686_0_gram410_run0 0 0 1 7 (-25507548262540) false = box27686_0_gram410_left := by decide +kernel

private def box27686_0_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram410_run0 0 0 1 7 (-25507548262540) true).map Grid.toRows)
private def box27686_0_gram410_right : Option (Grid 12) := box27686_0_gram410_rightRows.map Grid.ofRows
private theorem box27686_0_gram410_right_eq : splitChild? row27686Orientation.signs box27686_0_gram410_run0 0 0 1 7 (-25507548262540) true = box27686_0_gram410_right := by decide +kernel

private def box27686_0_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram410_left.bind (run row27686Orientation.signs 11 0x917497839183817387a1987197319180917497838173))).map Grid.toRows)
private def box27686_0_gram411_run0 : Option (Grid 12) := box27686_0_gram411_run0Rows.map Grid.ofRows
private theorem box27686_0_gram411_run0_eq : (box27686_0_gram410_left.bind (run row27686Orientation.signs 11 0x917497839183817387a1987197319180917497838173)) = box27686_0_gram411_run0 := by decide +kernel

private theorem box27686_0_gram411_run : box27686_0_gram410_left.bind (run row27686Orientation.signs 11 0x917497839183817387a1987197319180917497838173) = box27686_0_gram411_run0 :=
  box27686_0_gram411_run0_eq

def box27686_0_gram411 : Tree 12 := .close 11 0x917497839183817387a1987197319180917497838173
private theorem box27686_0_gram411_checked : box27686_0_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram410_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram411_run (by decide +kernel)

private def box27686_0_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram410_right.bind (run row27686Orientation.signs 32 0x82658673827352637621321063a886a561a5a685a6537653867263528571213063203210857382735273607287a153712130321081732173765375a1a371537170316320))).map Grid.toRows)
private def box27686_0_gram412_run0 : Option (Grid 12) := box27686_0_gram412_run0Rows.map Grid.ofRows
private theorem box27686_0_gram412_run0_eq : (box27686_0_gram410_right.bind (run row27686Orientation.signs 32 0x82658673827352637621321063a886a561a5a685a6537653867263528571213063203210857382735273607287a153712130321081732173765375a1a371537170316320)) = box27686_0_gram412_run0 := by decide +kernel

private def box27686_0_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram412_run0.bind (run row27686Orientation.signs 2 0x82658673))).map Grid.toRows)
private def box27686_0_gram412_run32 : Option (Grid 12) := box27686_0_gram412_run32Rows.map Grid.ofRows
private theorem box27686_0_gram412_run32_eq : (box27686_0_gram412_run0.bind (run row27686Orientation.signs 2 0x82658673)) = box27686_0_gram412_run32 := by decide +kernel

private theorem box27686_0_gram412_run : box27686_0_gram410_right.bind (run row27686Orientation.signs 34 0x82658673827352637621321063a886a561a5a685a6537653867263528571213063203210857382735273607287a153712130321081732173765375a1a371537170316320) = box27686_0_gram412_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x82658673827352637621321063a886a561a5a685a6537653867263528571213063203210857382735273607287a153712130321081732173765375a1a371537170316320 box27686_0_gram412_run0_eq (box27686_0_gram412_run32_eq)

def box27686_0_gram412 : Tree 12 := .close 34 0x82658673827352637621321063a886a561a5a685a6537653867263528571213063203210857382735273607287a153712130321081732173765375a1a371537170316320
private theorem box27686_0_gram412_checked : box27686_0_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram410_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram412_run (by decide +kernel)

def box27686_0_gram410 : Tree 12 := .split 3 0x9830807387a1 1 7 (-25507548262540) box27686_0_gram411 box27686_0_gram412
private theorem box27686_0_gram410_checked : box27686_0_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram406_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram410_run box27686_0_gram410_left_eq box27686_0_gram410_right_eq box27686_0_gram411_checked box27686_0_gram412_checked

def box27686_0_gram406 : Tree 12 := .split 2 0x75a1a471 3 7 (70248578464206) box27686_0_gram407 box27686_0_gram410
private theorem box27686_0_gram406_checked : box27686_0_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram402_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram406_run box27686_0_gram406_left_eq box27686_0_gram406_right_eq box27686_0_gram407_checked box27686_0_gram410_checked

def box27686_0_gram402 : Tree 12 := .split 7 0x7032213032102173213032102173 1 10 (37405218451168) box27686_0_gram403 box27686_0_gram406
private theorem box27686_0_gram402_checked : box27686_0_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram400_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram402_run box27686_0_gram402_left_eq box27686_0_gram402_right_eq box27686_0_gram403_checked box27686_0_gram406_checked

def box27686_0_gram400 : Tree 12 := .split 0 0x0 1 7 (-37405218451169) box27686_0_gram401 box27686_0_gram402
private theorem box27686_0_gram400_checked : box27686_0_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram399_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram400_run box27686_0_gram400_left_eq box27686_0_gram400_right_eq box27686_0_gram401_checked box27686_0_gram402_checked

private def box27686_0_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram399_right.bind (run row27686Orientation.signs 4 0x817387a184934371))).map Grid.toRows)
private def box27686_0_gram413_run0 : Option (Grid 12) := box27686_0_gram413_run0Rows.map Grid.ofRows
private theorem box27686_0_gram413_run0_eq : (box27686_0_gram399_right.bind (run row27686Orientation.signs 4 0x817387a184934371)) = box27686_0_gram413_run0 := by decide +kernel

private theorem box27686_0_gram413_run : box27686_0_gram399_right.bind (run row27686Orientation.signs 4 0x817387a184934371) = box27686_0_gram413_run0 :=
  box27686_0_gram413_run0_eq

private def box27686_0_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram413_run0 0 0 1 7 (-37405218451169) false).map Grid.toRows)
private def box27686_0_gram413_left : Option (Grid 12) := box27686_0_gram413_leftRows.map Grid.ofRows
private theorem box27686_0_gram413_left_eq : splitChild? row27686Orientation.signs box27686_0_gram413_run0 0 0 1 7 (-37405218451169) false = box27686_0_gram413_left := by decide +kernel

private def box27686_0_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram413_run0 0 0 1 7 (-37405218451169) true).map Grid.toRows)
private def box27686_0_gram413_right : Option (Grid 12) := box27686_0_gram413_rightRows.map Grid.ofRows
private theorem box27686_0_gram413_right_eq : splitChild? row27686Orientation.signs box27686_0_gram413_run0 0 0 1 7 (-37405218451169) true = box27686_0_gram413_right := by decide +kernel

private def box27686_0_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram413_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a1a4717031))).map Grid.toRows)
private def box27686_0_gram414_run0 : Option (Grid 12) := box27686_0_gram414_run0Rows.map Grid.ofRows
private theorem box27686_0_gram414_run0_eq : (box27686_0_gram413_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a1a4717031)) = box27686_0_gram414_run0 := by decide +kernel

private theorem box27686_0_gram414_run : box27686_0_gram413_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a1a4717031) = box27686_0_gram414_run0 :=
  box27686_0_gram414_run0_eq

def box27686_0_gram414 : Tree 12 := .close 9 0x87418490983084a78173807387a1a4717031
private theorem box27686_0_gram414_checked : box27686_0_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram413_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram414_run (by decide +kernel)

private theorem box27686_0_gram415_run : box27686_0_gram413_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram413_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram413_right

private def box27686_0_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram413_right 0 0 1 10 (37405218451168) false).map Grid.toRows)
private def box27686_0_gram415_left : Option (Grid 12) := box27686_0_gram415_leftRows.map Grid.ofRows
private theorem box27686_0_gram415_left_eq : splitChild? row27686Orientation.signs box27686_0_gram413_right 0 0 1 10 (37405218451168) false = box27686_0_gram415_left := by decide +kernel

private def box27686_0_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram413_right 0 0 1 10 (37405218451168) true).map Grid.toRows)
private def box27686_0_gram415_right : Option (Grid 12) := box27686_0_gram415_rightRows.map Grid.ofRows
private theorem box27686_0_gram415_right_eq : splitChild? row27686Orientation.signs box27686_0_gram413_right 0 0 1 10 (37405218451168) true = box27686_0_gram415_right := by decide +kernel

private def box27686_0_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram415_left.bind (run row27686Orientation.signs 32 0x7653849043909180984063207081408132708073607284a154a1a48170818490817380737653637287a184a170819830b3a884a78173807387a175a1a471a371))).map Grid.toRows)
private def box27686_0_gram416_run0 : Option (Grid 12) := box27686_0_gram416_run0Rows.map Grid.ofRows
private theorem box27686_0_gram416_run0_eq : (box27686_0_gram415_left.bind (run row27686Orientation.signs 32 0x7653849043909180984063207081408132708073607284a154a1a48170818490817380737653637287a184a170819830b3a884a78173807387a175a1a471a371)) = box27686_0_gram416_run0 := by decide +kernel

private theorem box27686_0_gram416_run : box27686_0_gram415_left.bind (run row27686Orientation.signs 32 0x7653849043909180984063207081408132708073607284a154a1a48170818490817380737653637287a184a170819830b3a884a78173807387a175a1a471a371) = box27686_0_gram416_run0 :=
  box27686_0_gram416_run0_eq

private def box27686_0_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram416_run0 0 0 3 7 (94562037123801) false).map Grid.toRows)
private def box27686_0_gram416_left : Option (Grid 12) := box27686_0_gram416_leftRows.map Grid.ofRows
private theorem box27686_0_gram416_left_eq : splitChild? row27686Orientation.signs box27686_0_gram416_run0 0 0 3 7 (94562037123801) false = box27686_0_gram416_left := by decide +kernel

private def box27686_0_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram416_run0 0 0 3 7 (94562037123801) true).map Grid.toRows)
private def box27686_0_gram416_right : Option (Grid 12) := box27686_0_gram416_rightRows.map Grid.ofRows
private theorem box27686_0_gram416_right_eq : splitChild? row27686Orientation.signs box27686_0_gram416_run0 0 0 3 7 (94562037123801) true = box27686_0_gram416_right := by decide +kernel

private def box27686_0_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram416_left.bind (run row27686Orientation.signs 15 0x408184906320321081738073765363726072213021737653637270313270))).map Grid.toRows)
private def box27686_0_gram417_run0 : Option (Grid 12) := box27686_0_gram417_run0Rows.map Grid.ofRows
private theorem box27686_0_gram417_run0_eq : (box27686_0_gram416_left.bind (run row27686Orientation.signs 15 0x408184906320321081738073765363726072213021737653637270313270)) = box27686_0_gram417_run0 := by decide +kernel

private theorem box27686_0_gram417_run : box27686_0_gram416_left.bind (run row27686Orientation.signs 15 0x408184906320321081738073765363726072213021737653637270313270) = box27686_0_gram417_run0 :=
  box27686_0_gram417_run0_eq

private def box27686_0_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram417_run0 0 0 1 7 (-25507548262540) false).map Grid.toRows)
private def box27686_0_gram417_left : Option (Grid 12) := box27686_0_gram417_leftRows.map Grid.ofRows
private theorem box27686_0_gram417_left_eq : splitChild? row27686Orientation.signs box27686_0_gram417_run0 0 0 1 7 (-25507548262540) false = box27686_0_gram417_left := by decide +kernel

private def box27686_0_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram417_run0 0 0 1 7 (-25507548262540) true).map Grid.toRows)
private def box27686_0_gram417_right : Option (Grid 12) := box27686_0_gram417_rightRows.map Grid.ofRows
private theorem box27686_0_gram417_right_eq : splitChild? row27686Orientation.signs box27686_0_gram417_run0 0 0 1 7 (-25507548262540) true = box27686_0_gram417_right := by decide +kernel

private def box27686_0_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram417_left.bind (run row27686Orientation.signs 3 0xa481a4718471))).map Grid.toRows)
private def box27686_0_gram418_run0 : Option (Grid 12) := box27686_0_gram418_run0Rows.map Grid.ofRows
private theorem box27686_0_gram418_run0_eq : (box27686_0_gram417_left.bind (run row27686Orientation.signs 3 0xa481a4718471)) = box27686_0_gram418_run0 := by decide +kernel

private theorem box27686_0_gram418_run : box27686_0_gram417_left.bind (run row27686Orientation.signs 3 0xa481a4718471) = box27686_0_gram418_run0 :=
  box27686_0_gram418_run0_eq

def box27686_0_gram418 : Tree 12 := .close 3 0xa481a4718471
private theorem box27686_0_gram418_checked : box27686_0_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram417_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram418_run (by decide +kernel)

private def box27686_0_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram417_right.bind (run row27686Orientation.signs 32 0x82b68273b25386403210b398b586528664a5a6536372607284a14081547153718541984086402130321064a5857382735273817321738073a6537653607287a175a184a1a4715471a371537175417031))).map Grid.toRows)
private def box27686_0_gram419_run0 : Option (Grid 12) := box27686_0_gram419_run0Rows.map Grid.ofRows
private theorem box27686_0_gram419_run0_eq : (box27686_0_gram417_right.bind (run row27686Orientation.signs 32 0x82b68273b25386403210b398b586528664a5a6536372607284a14081547153718541984086402130321064a5857382735273817321738073a6537653607287a175a184a1a4715471a371537175417031)) = box27686_0_gram419_run0 := by decide +kernel

private def box27686_0_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram419_run0.bind (run row27686Orientation.signs 8 0x82b68273b25386403210b398b5865286))).map Grid.toRows)
private def box27686_0_gram419_run32 : Option (Grid 12) := box27686_0_gram419_run32Rows.map Grid.ofRows
private theorem box27686_0_gram419_run32_eq : (box27686_0_gram419_run0.bind (run row27686Orientation.signs 8 0x82b68273b25386403210b398b5865286)) = box27686_0_gram419_run32 := by decide +kernel

private theorem box27686_0_gram419_run : box27686_0_gram417_right.bind (run row27686Orientation.signs 40 0x82b68273b25386403210b398b586528664a5a6536372607284a14081547153718541984086402130321064a5857382735273817321738073a6537653607287a175a184a1a4715471a371537175417031) = box27686_0_gram419_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x82b68273b25386403210b398b586528664a5a6536372607284a14081547153718541984086402130321064a5857382735273817321738073a6537653607287a175a184a1a4715471a371537175417031 box27686_0_gram419_run0_eq (box27686_0_gram419_run32_eq)

def box27686_0_gram419 : Tree 12 := .close 40 0x82b68273b25386403210b398b586528664a5a6536372607284a14081547153718541984086402130321064a5857382735273817321738073a6537653607287a175a184a1a4715471a371537175417031
private theorem box27686_0_gram419_checked : box27686_0_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram417_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram419_run (by decide +kernel)

def box27686_0_gram417 : Tree 12 := .split 15 0x408184906320321081738073765363726072213021737653637270313270 1 7 (-25507548262540) box27686_0_gram418 box27686_0_gram419
private theorem box27686_0_gram417_checked : box27686_0_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram416_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram417_run box27686_0_gram417_left_eq box27686_0_gram417_right_eq box27686_0_gram418_checked box27686_0_gram419_checked

private def box27686_0_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram416_right.bind (run row27686Orientation.signs 32 0x328782b687a1b2a1ba81a27132708640213086b996b8ba8764a5b193b1838073a6536372607284a154a1b781a48170814081983180318490b180327096508640b398b09864a5b193918381738073765350436372607287a184a154a150a1a481a081708140819541983190318031849032704387b7839183b0838173a073807376536372a37170313270))).map Grid.toRows)
private def box27686_0_gram420_run0 : Option (Grid 12) := box27686_0_gram420_run0Rows.map Grid.ofRows
private theorem box27686_0_gram420_run0_eq : (box27686_0_gram416_right.bind (run row27686Orientation.signs 32 0x328782b687a1b2a1ba81a27132708640213086b996b8ba8764a5b193b1838073a6536372607284a154a1b781a48170814081983180318490b180327096508640b398b09864a5b193918381738073765350436372607287a184a154a150a1a481a081708140819541983190318031849032704387b7839183b0838173a073807376536372a37170313270)) = box27686_0_gram420_run0 := by decide +kernel

private def box27686_0_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram420_run0.bind (run row27686Orientation.signs 32 0x328782b687a1b2a1ba81a27132708640213086b996b8ba8764a5b193b1838073a6536372607284a154a1b781a48170814081983180318490b180327096508640b398b09864a5b1939183))).map Grid.toRows)
private def box27686_0_gram420_run32 : Option (Grid 12) := box27686_0_gram420_run32Rows.map Grid.ofRows
private theorem box27686_0_gram420_run32_eq : (box27686_0_gram420_run0.bind (run row27686Orientation.signs 32 0x328782b687a1b2a1ba81a27132708640213086b996b8ba8764a5b193b1838073a6536372607284a154a1b781a48170814081983180318490b180327096508640b398b09864a5b1939183)) = box27686_0_gram420_run32 := by decide +kernel

private def box27686_0_gram420_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram420_run32.bind (run row27686Orientation.signs 5 0x328782b687a1b2a1ba81))).map Grid.toRows)
private def box27686_0_gram420_run64 : Option (Grid 12) := box27686_0_gram420_run64Rows.map Grid.ofRows
private theorem box27686_0_gram420_run64_eq : (box27686_0_gram420_run32.bind (run row27686Orientation.signs 5 0x328782b687a1b2a1ba81)) = box27686_0_gram420_run64 := by decide +kernel

private theorem box27686_0_gram420_run : box27686_0_gram416_right.bind (run row27686Orientation.signs 69 0x328782b687a1b2a1ba81a27132708640213086b996b8ba8764a5b193b1838073a6536372607284a154a1b781a48170814081983180318490b180327096508640b398b09864a5b193918381738073765350436372607287a184a154a150a1a481a081708140819541983190318031849032704387b7839183b0838173a073807376536372a37170313270) = box27686_0_gram420_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x328782b687a1b2a1ba81a27132708640213086b996b8ba8764a5b193b1838073a6536372607284a154a1b781a48170814081983180318490b180327096508640b398b09864a5b193918381738073765350436372607287a184a154a150a1a481a081708140819541983190318031849032704387b7839183b0838173a073807376536372a37170313270 box27686_0_gram420_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x328782b687a1b2a1ba81a27132708640213086b996b8ba8764a5b193b1838073a6536372607284a154a1b781a48170814081983180318490b180327096508640b398b09864a5b1939183 box27686_0_gram420_run32_eq (box27686_0_gram420_run64_eq))

def box27686_0_gram420 : Tree 12 := .close 69 0x328782b687a1b2a1ba81a27132708640213086b996b8ba8764a5b193b1838073a6536372607284a154a1b781a48170814081983180318490b180327096508640b398b09864a5b193918381738073765350436372607287a184a154a150a1a481a081708140819541983190318031849032704387b7839183b0838173a073807376536372a37170313270
private theorem box27686_0_gram420_checked : box27686_0_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram416_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram420_run (by decide +kernel)

def box27686_0_gram416 : Tree 12 := .split 32 0x7653849043909180984063207081408132708073607284a154a1a48170818490817380737653637287a184a170819830b3a884a78173807387a175a1a471a371 3 7 (94562037123801) box27686_0_gram417 box27686_0_gram420
private theorem box27686_0_gram416_checked : box27686_0_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram415_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram416_run box27686_0_gram416_left_eq box27686_0_gram416_right_eq box27686_0_gram417_checked box27686_0_gram420_checked

private theorem box27686_0_gram421_run : box27686_0_gram415_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram415_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram415_right

private def box27686_0_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram415_right 0 0 3 7 (94562037123801) false).map Grid.toRows)
private def box27686_0_gram421_left : Option (Grid 12) := box27686_0_gram421_leftRows.map Grid.ofRows
private theorem box27686_0_gram421_left_eq : splitChild? row27686Orientation.signs box27686_0_gram415_right 0 0 3 7 (94562037123801) false = box27686_0_gram421_left := by decide +kernel

private def box27686_0_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram415_right 0 0 3 7 (94562037123801) true).map Grid.toRows)
private def box27686_0_gram421_right : Option (Grid 12) := box27686_0_gram421_rightRows.map Grid.ofRows
private theorem box27686_0_gram421_right_eq : splitChild? row27686Orientation.signs box27686_0_gram415_right 0 0 3 7 (94562037123801) true = box27686_0_gram421_right := by decide +kernel

private def box27686_0_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram421_left.bind (run row27686Orientation.signs 5 0x32709830817380737031))).map Grid.toRows)
private def box27686_0_gram422_run0 : Option (Grid 12) := box27686_0_gram422_run0Rows.map Grid.ofRows
private theorem box27686_0_gram422_run0_eq : (box27686_0_gram421_left.bind (run row27686Orientation.signs 5 0x32709830817380737031)) = box27686_0_gram422_run0 := by decide +kernel

private theorem box27686_0_gram422_run : box27686_0_gram421_left.bind (run row27686Orientation.signs 5 0x32709830817380737031) = box27686_0_gram422_run0 :=
  box27686_0_gram422_run0_eq

private def box27686_0_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram422_run0 0 0 1 7 (-25507548262540) false).map Grid.toRows)
private def box27686_0_gram422_left : Option (Grid 12) := box27686_0_gram422_leftRows.map Grid.ofRows
private theorem box27686_0_gram422_left_eq : splitChild? row27686Orientation.signs box27686_0_gram422_run0 0 0 1 7 (-25507548262540) false = box27686_0_gram422_left := by decide +kernel

private def box27686_0_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram422_run0 0 0 1 7 (-25507548262540) true).map Grid.toRows)
private def box27686_0_gram422_right : Option (Grid 12) := box27686_0_gram422_rightRows.map Grid.ofRows
private theorem box27686_0_gram422_right_eq : splitChild? row27686Orientation.signs box27686_0_gram422_run0 0 0 1 7 (-25507548262540) true = box27686_0_gram422_right := by decide +kernel

private def box27686_0_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram422_left.bind (run row27686Orientation.signs 13 0x917497839183817387a1987197319180917497838173807387a1))).map Grid.toRows)
private def box27686_0_gram423_run0 : Option (Grid 12) := box27686_0_gram423_run0Rows.map Grid.ofRows
private theorem box27686_0_gram423_run0_eq : (box27686_0_gram422_left.bind (run row27686Orientation.signs 13 0x917497839183817387a1987197319180917497838173807387a1)) = box27686_0_gram423_run0 := by decide +kernel

private theorem box27686_0_gram423_run : box27686_0_gram422_left.bind (run row27686Orientation.signs 13 0x917497839183817387a1987197319180917497838173807387a1) = box27686_0_gram423_run0 :=
  box27686_0_gram423_run0_eq

def box27686_0_gram423 : Tree 12 := .close 13 0x917497839183817387a1987197319180917497838173807387a1
private theorem box27686_0_gram423_checked : box27686_0_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram422_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram423_run (by decide +kernel)

private def box27686_0_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram422_right.bind (run row27686Orientation.signs 15 0x3210765321306320321060728473765353718490213063203210217375a1))).map Grid.toRows)
private def box27686_0_gram424_run0 : Option (Grid 12) := box27686_0_gram424_run0Rows.map Grid.ofRows
private theorem box27686_0_gram424_run0_eq : (box27686_0_gram422_right.bind (run row27686Orientation.signs 15 0x3210765321306320321060728473765353718490213063203210217375a1)) = box27686_0_gram424_run0 := by decide +kernel

private theorem box27686_0_gram424_run : box27686_0_gram422_right.bind (run row27686Orientation.signs 15 0x3210765321306320321060728473765353718490213063203210217375a1) = box27686_0_gram424_run0 :=
  box27686_0_gram424_run0_eq

private def box27686_0_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram424_run0 0 0 1 10 (49302888639797) false).map Grid.toRows)
private def box27686_0_gram424_left : Option (Grid 12) := box27686_0_gram424_leftRows.map Grid.ofRows
private theorem box27686_0_gram424_left_eq : splitChild? row27686Orientation.signs box27686_0_gram424_run0 0 0 1 10 (49302888639797) false = box27686_0_gram424_left := by decide +kernel

private def box27686_0_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram424_run0 0 0 1 10 (49302888639797) true).map Grid.toRows)
private def box27686_0_gram424_right : Option (Grid 12) := box27686_0_gram424_rightRows.map Grid.ofRows
private theorem box27686_0_gram424_right_eq : splitChild? row27686Orientation.signs box27686_0_gram424_run0 0 0 1 10 (49302888639797) true = box27686_0_gram424_right := by decide +kernel

private def box27686_0_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram424_left.bind (run row27686Orientation.signs 19 0x826586735263763263a886a5a685a653635285a153716320857382735273607287a175a1a371))).map Grid.toRows)
private def box27686_0_gram425_run0 : Option (Grid 12) := box27686_0_gram425_run0Rows.map Grid.ofRows
private theorem box27686_0_gram425_run0_eq : (box27686_0_gram424_left.bind (run row27686Orientation.signs 19 0x826586735263763263a886a5a685a653635285a153716320857382735273607287a175a1a371)) = box27686_0_gram425_run0 := by decide +kernel

private theorem box27686_0_gram425_run : box27686_0_gram424_left.bind (run row27686Orientation.signs 19 0x826586735263763263a886a5a685a653635285a153716320857382735273607287a175a1a371) = box27686_0_gram425_run0 :=
  box27686_0_gram425_run0_eq

def box27686_0_gram425 : Tree 12 := .close 19 0x826586735263763263a886a5a685a653635285a153716320857382735273607287a175a1a371
private theorem box27686_0_gram425_checked : box27686_0_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram424_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram425_run (by decide +kernel)

private def box27686_0_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram424_right.bind (run row27686Orientation.signs 28 0x8562865286717621528686a561a58265857382735273a6537653635287a185715371864064a552738173607287a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_0_gram426_run0 : Option (Grid 12) := box27686_0_gram426_run0Rows.map Grid.ofRows
private theorem box27686_0_gram426_run0_eq : (box27686_0_gram424_right.bind (run row27686Orientation.signs 28 0x8562865286717621528686a561a58265857382735273a6537653635287a185715371864064a552738173607287a175a184a154a1a471a371)) = box27686_0_gram426_run0 := by decide +kernel

private theorem box27686_0_gram426_run : box27686_0_gram424_right.bind (run row27686Orientation.signs 28 0x8562865286717621528686a561a58265857382735273a6537653635287a185715371864064a552738173607287a175a184a154a1a471a371) = box27686_0_gram426_run0 :=
  box27686_0_gram426_run0_eq

def box27686_0_gram426 : Tree 12 := .close 28 0x8562865286717621528686a561a58265857382735273a6537653635287a185715371864064a552738173607287a175a184a154a1a471a371
private theorem box27686_0_gram426_checked : box27686_0_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram424_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram426_run (by decide +kernel)

def box27686_0_gram424 : Tree 12 := .split 15 0x3210765321306320321060728473765353718490213063203210217375a1 1 10 (49302888639797) box27686_0_gram425 box27686_0_gram426
private theorem box27686_0_gram424_checked : box27686_0_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram422_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram424_run box27686_0_gram424_left_eq box27686_0_gram424_right_eq box27686_0_gram425_checked box27686_0_gram426_checked

def box27686_0_gram422 : Tree 12 := .split 5 0x32709830817380737031 1 7 (-25507548262540) box27686_0_gram423 box27686_0_gram424
private theorem box27686_0_gram422_checked : box27686_0_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram421_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram422_run box27686_0_gram422_left_eq box27686_0_gram422_right_eq box27686_0_gram423_checked box27686_0_gram424_checked

private def box27686_0_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram421_right.bind (run row27686Orientation.signs 8 0x9180983084738173807387a181737031))).map Grid.toRows)
private def box27686_0_gram427_run0 : Option (Grid 12) := box27686_0_gram427_run0Rows.map Grid.ofRows
private theorem box27686_0_gram427_run0_eq : (box27686_0_gram421_right.bind (run row27686Orientation.signs 8 0x9180983084738173807387a181737031)) = box27686_0_gram427_run0 := by decide +kernel

private theorem box27686_0_gram427_run : box27686_0_gram421_right.bind (run row27686Orientation.signs 8 0x9180983084738173807387a181737031) = box27686_0_gram427_run0 :=
  box27686_0_gram427_run0_eq

private def box27686_0_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram427_run0 0 0 1 7 (-25507548262540) false).map Grid.toRows)
private def box27686_0_gram427_left : Option (Grid 12) := box27686_0_gram427_leftRows.map Grid.ofRows
private theorem box27686_0_gram427_left_eq : splitChild? row27686Orientation.signs box27686_0_gram427_run0 0 0 1 7 (-25507548262540) false = box27686_0_gram427_left := by decide +kernel

private def box27686_0_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram427_run0 0 0 1 7 (-25507548262540) true).map Grid.toRows)
private def box27686_0_gram427_right : Option (Grid 12) := box27686_0_gram427_rightRows.map Grid.ofRows
private theorem box27686_0_gram427_right_eq : splitChild? row27686Orientation.signs box27686_0_gram427_run0 0 0 1 7 (-25507548262540) true = box27686_0_gram427_right := by decide +kernel

private def box27686_0_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram427_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_0_gram428_run0 : Option (Grid 12) := box27686_0_gram428_run0Rows.map Grid.ofRows
private theorem box27686_0_gram428_run0_eq : (box27686_0_gram427_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_0_gram428_run0 := by decide +kernel

private theorem box27686_0_gram428_run : box27686_0_gram427_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_0_gram428_run0 :=
  box27686_0_gram428_run0_eq

def box27686_0_gram428 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_0_gram428_checked : box27686_0_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram427_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram428_run (by decide +kernel)

private def box27686_0_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram427_right.bind (run row27686Orientation.signs 21 0x765363206072765364518490632040815471537184903270a0738073607287a175a184a1a47176517031))).map Grid.toRows)
private def box27686_0_gram429_run0 : Option (Grid 12) := box27686_0_gram429_run0Rows.map Grid.ofRows
private theorem box27686_0_gram429_run0_eq : (box27686_0_gram427_right.bind (run row27686Orientation.signs 21 0x765363206072765364518490632040815471537184903270a0738073607287a175a184a1a47176517031)) = box27686_0_gram429_run0 := by decide +kernel

private theorem box27686_0_gram429_run : box27686_0_gram427_right.bind (run row27686Orientation.signs 21 0x765363206072765364518490632040815471537184903270a0738073607287a175a184a1a47176517031) = box27686_0_gram429_run0 :=
  box27686_0_gram429_run0_eq

private def box27686_0_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram429_run0 0 0 1 10 (49302888639797) false).map Grid.toRows)
private def box27686_0_gram429_left : Option (Grid 12) := box27686_0_gram429_leftRows.map Grid.ofRows
private theorem box27686_0_gram429_left_eq : splitChild? row27686Orientation.signs box27686_0_gram429_run0 0 0 1 10 (49302888639797) false = box27686_0_gram429_left := by decide +kernel

private def box27686_0_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram429_run0 0 0 1 10 (49302888639797) true).map Grid.toRows)
private def box27686_0_gram429_right : Option (Grid 12) := box27686_0_gram429_rightRows.map Grid.ofRows
private theorem box27686_0_gram429_right_eq : splitChild? row27686Orientation.signs box27686_0_gram429_run0 0 0 1 10 (49302888639797) true = box27686_0_gram429_right := by decide +kernel

private def box27686_0_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram429_left.bind (run row27686Orientation.signs 30 0x98b6867596536352763263b996b8b398528682658273527385a15371954198408640632064a5918385738173a653607287a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_0_gram430_run0 : Option (Grid 12) := box27686_0_gram430_run0Rows.map Grid.ofRows
private theorem box27686_0_gram430_run0_eq : (box27686_0_gram429_left.bind (run row27686Orientation.signs 30 0x98b6867596536352763263b996b8b398528682658273527385a15371954198408640632064a5918385738173a653607287a175a184a154a1a471a371)) = box27686_0_gram430_run0 := by decide +kernel

private theorem box27686_0_gram430_run : box27686_0_gram429_left.bind (run row27686Orientation.signs 30 0x98b6867596536352763263b996b8b398528682658273527385a15371954198408640632064a5918385738173a653607287a175a184a154a1a471a371) = box27686_0_gram430_run0 :=
  box27686_0_gram430_run0_eq

def box27686_0_gram430 : Tree 12 := .close 30 0x98b6867596536352763263b996b8b398528682658273527385a15371954198408640632064a5918385738173a653607287a175a184a154a1a471a371
private theorem box27686_0_gram430_checked : box27686_0_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram429_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram430_run (by decide +kernel)

private def box27686_0_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram429_right.bind (run row27686Orientation.signs 32 0x7062608176516187608761757632762063b960a996b8b398a685a97497836072a08185719840864064a5a983857381738073a6537653607287a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_0_gram431_run0 : Option (Grid 12) := box27686_0_gram431_run0Rows.map Grid.ofRows
private theorem box27686_0_gram431_run0_eq : (box27686_0_gram429_right.bind (run row27686Orientation.signs 32 0x7062608176516187608761757632762063b960a996b8b398a685a97497836072a08185719840864064a5a983857381738073a6537653607287a175a184a154a1a471a371)) = box27686_0_gram431_run0 := by decide +kernel

private def box27686_0_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram431_run0.bind (run row27686Orientation.signs 2 0x70626081))).map Grid.toRows)
private def box27686_0_gram431_run32 : Option (Grid 12) := box27686_0_gram431_run32Rows.map Grid.ofRows
private theorem box27686_0_gram431_run32_eq : (box27686_0_gram431_run0.bind (run row27686Orientation.signs 2 0x70626081)) = box27686_0_gram431_run32 := by decide +kernel

private theorem box27686_0_gram431_run : box27686_0_gram429_right.bind (run row27686Orientation.signs 34 0x7062608176516187608761757632762063b960a996b8b398a685a97497836072a08185719840864064a5a983857381738073a6537653607287a175a184a154a1a471a371) = box27686_0_gram431_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x7062608176516187608761757632762063b960a996b8b398a685a97497836072a08185719840864064a5a983857381738073a6537653607287a175a184a154a1a471a371 box27686_0_gram431_run0_eq (box27686_0_gram431_run32_eq)

def box27686_0_gram431 : Tree 12 := .close 34 0x7062608176516187608761757632762063b960a996b8b398a685a97497836072a08185719840864064a5a983857381738073a6537653607287a175a184a154a1a471a371
private theorem box27686_0_gram431_checked : box27686_0_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram429_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram431_run (by decide +kernel)

def box27686_0_gram429 : Tree 12 := .split 21 0x765363206072765364518490632040815471537184903270a0738073607287a175a184a1a47176517031 1 10 (49302888639797) box27686_0_gram430 box27686_0_gram431
private theorem box27686_0_gram429_checked : box27686_0_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram427_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram429_run box27686_0_gram429_left_eq box27686_0_gram429_right_eq box27686_0_gram430_checked box27686_0_gram431_checked

def box27686_0_gram427 : Tree 12 := .split 8 0x9180983084738173807387a181737031 1 7 (-25507548262540) box27686_0_gram428 box27686_0_gram429
private theorem box27686_0_gram427_checked : box27686_0_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram421_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram427_run box27686_0_gram427_left_eq box27686_0_gram427_right_eq box27686_0_gram428_checked box27686_0_gram429_checked

def box27686_0_gram421 : Tree 12 := .split 0 0x0 3 7 (94562037123801) box27686_0_gram422 box27686_0_gram427
private theorem box27686_0_gram421_checked : box27686_0_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram415_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram421_run box27686_0_gram421_left_eq box27686_0_gram421_right_eq box27686_0_gram422_checked box27686_0_gram427_checked

def box27686_0_gram415 : Tree 12 := .split 0 0x0 1 10 (37405218451168) box27686_0_gram416 box27686_0_gram421
private theorem box27686_0_gram415_checked : box27686_0_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram413_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram415_run box27686_0_gram415_left_eq box27686_0_gram415_right_eq box27686_0_gram416_checked box27686_0_gram421_checked

def box27686_0_gram413 : Tree 12 := .split 4 0x817387a184934371 1 7 (-37405218451169) box27686_0_gram414 box27686_0_gram415
private theorem box27686_0_gram413_checked : box27686_0_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram399_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram413_run box27686_0_gram413_left_eq box27686_0_gram413_right_eq box27686_0_gram414_checked box27686_0_gram415_checked

def box27686_0_gram399 : Tree 12 := .split 0 0x0 3 7 (82405307794004) box27686_0_gram400 box27686_0_gram413
theorem box27686_0_gram399_checked : box27686_0_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram398_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram399_run box27686_0_gram399_left_eq box27686_0_gram399_right_eq box27686_0_gram400_checked box27686_0_gram413_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
