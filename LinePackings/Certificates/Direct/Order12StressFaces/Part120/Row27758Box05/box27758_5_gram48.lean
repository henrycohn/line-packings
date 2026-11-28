module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box05.Bounds

/-! # Gram checks for row 27758 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_5_gram48_run : box27758_5_gram20_right.bind (run row27758Orientation.signs 0 0x0) = box27758_5_gram20_right :=
  run_from_zero row27758Orientation.signs 0 box27758_5_gram20_right

private def box27758_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram20_right 0 0 4 6 (-69132184190017) false).map Grid.toRows)
private def box27758_5_gram48_left : Option (Grid 12) := box27758_5_gram48_leftRows.map Grid.ofRows
private theorem box27758_5_gram48_left_eq : splitChild? row27758Orientation.signs box27758_5_gram20_right 0 0 4 6 (-69132184190017) false = box27758_5_gram48_left := by decide +kernel

private def box27758_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram20_right 0 0 4 6 (-69132184190017) true).map Grid.toRows)
private def box27758_5_gram48_right : Option (Grid 12) := box27758_5_gram48_rightRows.map Grid.ofRows
private theorem box27758_5_gram48_right_eq : splitChild? row27758Orientation.signs box27758_5_gram20_right 0 0 4 6 (-69132184190017) true = box27758_5_gram48_right := by decide +kernel

private theorem box27758_5_gram49_run : box27758_5_gram48_left.bind (run row27758Orientation.signs 0 0x0) = box27758_5_gram48_left :=
  run_from_zero row27758Orientation.signs 0 box27758_5_gram48_left

private def box27758_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram48_left 0 0 1 9 (166732029938955) false).map Grid.toRows)
private def box27758_5_gram49_left : Option (Grid 12) := box27758_5_gram49_leftRows.map Grid.ofRows
private theorem box27758_5_gram49_left_eq : splitChild? row27758Orientation.signs box27758_5_gram48_left 0 0 1 9 (166732029938955) false = box27758_5_gram49_left := by decide +kernel

private def box27758_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram48_left 0 0 1 9 (166732029938955) true).map Grid.toRows)
private def box27758_5_gram49_right : Option (Grid 12) := box27758_5_gram49_rightRows.map Grid.ofRows
private theorem box27758_5_gram49_right_eq : splitChild? row27758Orientation.signs box27758_5_gram48_left 0 0 1 9 (166732029938955) true = box27758_5_gram49_right := by decide +kernel

private def box27758_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram49_left.bind (run row27758Orientation.signs 5 0x40317381438181934391))).map Grid.toRows)
private def box27758_5_gram50_run0 : Option (Grid 12) := box27758_5_gram50_run0Rows.map Grid.ofRows
private theorem box27758_5_gram50_run0_eq : (box27758_5_gram49_left.bind (run row27758Orientation.signs 5 0x40317381438181934391)) = box27758_5_gram50_run0 := by decide +kernel

private theorem box27758_5_gram50_run : box27758_5_gram49_left.bind (run row27758Orientation.signs 5 0x40317381438181934391) = box27758_5_gram50_run0 :=
  box27758_5_gram50_run0_eq

private def box27758_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram50_run0 0 0 4 6 (-91944236588366) false).map Grid.toRows)
private def box27758_5_gram50_left : Option (Grid 12) := box27758_5_gram50_leftRows.map Grid.ofRows
private theorem box27758_5_gram50_left_eq : splitChild? row27758Orientation.signs box27758_5_gram50_run0 0 0 4 6 (-91944236588366) false = box27758_5_gram50_left := by decide +kernel

private def box27758_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram50_run0 0 0 4 6 (-91944236588366) true).map Grid.toRows)
private def box27758_5_gram50_right : Option (Grid 12) := box27758_5_gram50_rightRows.map Grid.ofRows
private theorem box27758_5_gram50_right_eq : splitChild? row27758Orientation.signs box27758_5_gram50_run0 0 0 4 6 (-91944236588366) true = box27758_5_gram50_right := by decide +kernel

private theorem box27758_5_gram51_run : box27758_5_gram50_left.bind (run row27758Orientation.signs 0 0x0) = box27758_5_gram50_left :=
  run_from_zero row27758Orientation.signs 0 box27758_5_gram50_left

private def box27758_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram50_left 0 0 1 9 (147095795618377) false).map Grid.toRows)
private def box27758_5_gram51_left : Option (Grid 12) := box27758_5_gram51_leftRows.map Grid.ofRows
private theorem box27758_5_gram51_left_eq : splitChild? row27758Orientation.signs box27758_5_gram50_left 0 0 1 9 (147095795618377) false = box27758_5_gram51_left := by decide +kernel

private def box27758_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram50_left 0 0 1 9 (147095795618377) true).map Grid.toRows)
private def box27758_5_gram51_right : Option (Grid 12) := box27758_5_gram51_rightRows.map Grid.ofRows
private theorem box27758_5_gram51_right_eq : splitChild? row27758Orientation.signs box27758_5_gram50_left 0 0 1 9 (147095795618377) true = box27758_5_gram51_right := by decide +kernel

private def box27758_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram51_left.bind (run row27758Orientation.signs 22 0x7054759497644031823076206094804370628491438170818741803140316094819343918091509195419031))).map Grid.toRows)
private def box27758_5_gram52_run0 : Option (Grid 12) := box27758_5_gram52_run0Rows.map Grid.ofRows
private theorem box27758_5_gram52_run0_eq : (box27758_5_gram51_left.bind (run row27758Orientation.signs 22 0x7054759497644031823076206094804370628491438170818741803140316094819343918091509195419031)) = box27758_5_gram52_run0 := by decide +kernel

private theorem box27758_5_gram52_run : box27758_5_gram51_left.bind (run row27758Orientation.signs 22 0x7054759497644031823076206094804370628491438170818741803140316094819343918091509195419031) = box27758_5_gram52_run0 :=
  box27758_5_gram52_run0_eq

private def box27758_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram52_run0 0 0 4 6 (-103350262787541) false).map Grid.toRows)
private def box27758_5_gram52_left : Option (Grid 12) := box27758_5_gram52_leftRows.map Grid.ofRows
private theorem box27758_5_gram52_left_eq : splitChild? row27758Orientation.signs box27758_5_gram52_run0 0 0 4 6 (-103350262787541) false = box27758_5_gram52_left := by decide +kernel

private def box27758_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram52_run0 0 0 4 6 (-103350262787541) true).map Grid.toRows)
private def box27758_5_gram52_right : Option (Grid 12) := box27758_5_gram52_rightRows.map Grid.ofRows
private theorem box27758_5_gram52_right_eq : splitChild? row27758Orientation.signs box27758_5_gram52_run0 0 0 4 6 (-103350262787541) true = box27758_5_gram52_right := by decide +kernel

private def box27758_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram52_left.bind (run row27758Orientation.signs 21 0x706270818071607170618741764171906170971087107610607270629741764176207194619460949764))).map Grid.toRows)
private def box27758_5_gram53_run0 : Option (Grid 12) := box27758_5_gram53_run0Rows.map Grid.ofRows
private theorem box27758_5_gram53_run0_eq : (box27758_5_gram52_left.bind (run row27758Orientation.signs 21 0x706270818071607170618741764171906170971087107610607270629741764176207194619460949764)) = box27758_5_gram53_run0 := by decide +kernel

private theorem box27758_5_gram53_run : box27758_5_gram52_left.bind (run row27758Orientation.signs 21 0x706270818071607170618741764171906170971087107610607270629741764176207194619460949764) = box27758_5_gram53_run0 :=
  box27758_5_gram53_run0_eq

def box27758_5_gram53 : Tree 12 := .close 21 0x706270818071607170618741764171906170971087107610607270629741764176207194619460949764
private theorem box27758_5_gram53_checked : box27758_5_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram52_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram53_run (by decide +kernel)

private def box27758_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram52_right.bind (run row27758Orientation.signs 15 0xa461a061a16565747541762171949764a062826186417621216061946094))).map Grid.toRows)
private def box27758_5_gram54_run0 : Option (Grid 12) := box27758_5_gram54_run0Rows.map Grid.ofRows
private theorem box27758_5_gram54_run0_eq : (box27758_5_gram52_right.bind (run row27758Orientation.signs 15 0xa461a061a16565747541762171949764a062826186417621216061946094)) = box27758_5_gram54_run0 := by decide +kernel

private theorem box27758_5_gram54_run : box27758_5_gram52_right.bind (run row27758Orientation.signs 15 0xa461a061a16565747541762171949764a062826186417621216061946094) = box27758_5_gram54_run0 :=
  box27758_5_gram54_run0_eq

private def box27758_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram54_run0 0 0 1 9 (137277678458088) false).map Grid.toRows)
private def box27758_5_gram54_left : Option (Grid 12) := box27758_5_gram54_leftRows.map Grid.ofRows
private theorem box27758_5_gram54_left_eq : splitChild? row27758Orientation.signs box27758_5_gram54_run0 0 0 1 9 (137277678458088) false = box27758_5_gram54_left := by decide +kernel

private def box27758_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram54_run0 0 0 1 9 (137277678458088) true).map Grid.toRows)
private def box27758_5_gram54_right : Option (Grid 12) := box27758_5_gram54_rightRows.map Grid.ofRows
private theorem box27758_5_gram54_right_eq : splitChild? row27758Orientation.signs box27758_5_gram54_run0 0 0 1 9 (137277678458088) true = box27758_5_gram54_right := by decide +kernel

private def box27758_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram54_left.bind (run row27758Orientation.signs 25 0x60a5a065657450746072a0627062a281827182618741764176212160a1656594619460948193879170915091974195419031))).map Grid.toRows)
private def box27758_5_gram55_run0 : Option (Grid 12) := box27758_5_gram55_run0Rows.map Grid.ofRows
private theorem box27758_5_gram55_run0_eq : (box27758_5_gram54_left.bind (run row27758Orientation.signs 25 0x60a5a065657450746072a0627062a281827182618741764176212160a1656594619460948193879170915091974195419031)) = box27758_5_gram55_run0 := by decide +kernel

private theorem box27758_5_gram55_run : box27758_5_gram54_left.bind (run row27758Orientation.signs 25 0x60a5a065657450746072a0627062a281827182618741764176212160a1656594619460948193879170915091974195419031) = box27758_5_gram55_run0 :=
  box27758_5_gram55_run0_eq

def box27758_5_gram55 : Tree 12 := .close 25 0x60a5a065657450746072a0627062a281827182618741764176212160a1656594619460948193879170915091974195419031
private theorem box27758_5_gram55_checked : box27758_5_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram55_run (by decide +kernel)

private def box27758_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram54_right.bind (run row27758Orientation.signs 22 0xa154a462a162a28142818271a261826187412180a450a16565946194a0848493819380434391509195419031))).map Grid.toRows)
private def box27758_5_gram56_run0 : Option (Grid 12) := box27758_5_gram56_run0Rows.map Grid.ofRows
private theorem box27758_5_gram56_run0_eq : (box27758_5_gram54_right.bind (run row27758Orientation.signs 22 0xa154a462a162a28142818271a261826187412180a450a16565946194a0848493819380434391509195419031)) = box27758_5_gram56_run0 := by decide +kernel

private theorem box27758_5_gram56_run : box27758_5_gram54_right.bind (run row27758Orientation.signs 22 0xa154a462a162a28142818271a261826187412180a450a16565946194a0848493819380434391509195419031) = box27758_5_gram56_run0 :=
  box27758_5_gram56_run0_eq

def box27758_5_gram56 : Tree 12 := .close 22 0xa154a462a162a28142818271a261826187412180a450a16565946194a0848493819380434391509195419031
private theorem box27758_5_gram56_checked : box27758_5_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram56_run (by decide +kernel)

def box27758_5_gram54 : Tree 12 := .split 15 0xa461a061a16565747541762171949764a062826186417621216061946094 1 9 (137277678458088) box27758_5_gram55 box27758_5_gram56
private theorem box27758_5_gram54_checked : box27758_5_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram52_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram54_run box27758_5_gram54_left_eq box27758_5_gram54_right_eq box27758_5_gram55_checked box27758_5_gram56_checked

def box27758_5_gram52 : Tree 12 := .split 22 0x7054759497644031823076206094804370628491438170818741803140316094819343918091509195419031 4 6 (-103350262787541) box27758_5_gram53 box27758_5_gram54
private theorem box27758_5_gram52_checked : box27758_5_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram51_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram52_run box27758_5_gram52_left_eq box27758_5_gram52_right_eq box27758_5_gram53_checked box27758_5_gram54_checked

private def box27758_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram51_right.bind (run row27758Orientation.signs 32 0x71b8b1a587647164b593b193a1828271a26182617621b9802180b398a165b9846574b183b083826176218490b48021608640b39882b76094b9847584876465434081534176218490b480216076206094b083b0724381708140818741854180318490619481934391809195419031))).map Grid.toRows)
private def box27758_5_gram57_run0 : Option (Grid 12) := box27758_5_gram57_run0Rows.map Grid.ofRows
private theorem box27758_5_gram57_run0_eq : (box27758_5_gram51_right.bind (run row27758Orientation.signs 32 0x71b8b1a587647164b593b193a1828271a26182617621b9802180b398a165b9846574b183b083826176218490b48021608640b39882b76094b9847584876465434081534176218490b480216076206094b083b0724381708140818741854180318490619481934391809195419031)) = box27758_5_gram57_run0 := by decide +kernel

private def box27758_5_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram57_run0.bind (run row27758Orientation.signs 23 0x71b8b1a587647164b593b193a1828271a26182617621b9802180b398a165b9846574b183b083826176218490b480))).map Grid.toRows)
private def box27758_5_gram57_run32 : Option (Grid 12) := box27758_5_gram57_run32Rows.map Grid.ofRows
private theorem box27758_5_gram57_run32_eq : (box27758_5_gram57_run0.bind (run row27758Orientation.signs 23 0x71b8b1a587647164b593b193a1828271a26182617621b9802180b398a165b9846574b183b083826176218490b480)) = box27758_5_gram57_run32 := by decide +kernel

private theorem box27758_5_gram57_run : box27758_5_gram51_right.bind (run row27758Orientation.signs 55 0x71b8b1a587647164b593b193a1828271a26182617621b9802180b398a165b9846574b183b083826176218490b48021608640b39882b76094b9847584876465434081534176218490b480216076206094b083b0724381708140818741854180318490619481934391809195419031) = box27758_5_gram57_run32 :=
  run_from_eq row27758Orientation.signs 32 23 0x71b8b1a587647164b593b193a1828271a26182617621b9802180b398a165b9846574b183b083826176218490b48021608640b39882b76094b9847584876465434081534176218490b480216076206094b083b0724381708140818741854180318490619481934391809195419031 box27758_5_gram57_run0_eq (box27758_5_gram57_run32_eq)

def box27758_5_gram57 : Tree 12 := .close 55 0x71b8b1a587647164b593b193a1828271a26182617621b9802180b398a165b9846574b183b083826176218490b48021608640b39882b76094b9847584876465434081534176218490b480216076206094b083b0724381708140818741854180318490619481934391809195419031
private theorem box27758_5_gram57_checked : box27758_5_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram57_run (by decide +kernel)

def box27758_5_gram51 : Tree 12 := .split 0 0x0 1 9 (147095795618377) box27758_5_gram52 box27758_5_gram57
private theorem box27758_5_gram51_checked : box27758_5_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram51_run box27758_5_gram51_left_eq box27758_5_gram51_right_eq box27758_5_gram52_checked box27758_5_gram57_checked

private theorem box27758_5_gram58_run : box27758_5_gram50_right.bind (run row27758Orientation.signs 0 0x0) = box27758_5_gram50_right :=
  run_from_zero row27758Orientation.signs 0 box27758_5_gram50_right

private def box27758_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram50_right 0 0 1 9 (147095795618377) false).map Grid.toRows)
private def box27758_5_gram58_left : Option (Grid 12) := box27758_5_gram58_leftRows.map Grid.ofRows
private theorem box27758_5_gram58_left_eq : splitChild? row27758Orientation.signs box27758_5_gram50_right 0 0 1 9 (147095795618377) false = box27758_5_gram58_left := by decide +kernel

private def box27758_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram50_right 0 0 1 9 (147095795618377) true).map Grid.toRows)
private def box27758_5_gram58_right : Option (Grid 12) := box27758_5_gram58_rightRows.map Grid.ofRows
private theorem box27758_5_gram58_right_eq : splitChild? row27758Orientation.signs box27758_5_gram50_right 0 0 1 9 (147095795618377) true = box27758_5_gram58_right := by decide +kernel

private def box27758_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram58_left.bind (run row27758Orientation.signs 13 0x5341403182304381708187418031819343918091509195419031))).map Grid.toRows)
private def box27758_5_gram59_run0 : Option (Grid 12) := box27758_5_gram59_run0Rows.map Grid.ofRows
private theorem box27758_5_gram59_run0_eq : (box27758_5_gram58_left.bind (run row27758Orientation.signs 13 0x5341403182304381708187418031819343918091509195419031)) = box27758_5_gram59_run0 := by decide +kernel

private theorem box27758_5_gram59_run : box27758_5_gram58_left.bind (run row27758Orientation.signs 13 0x5341403182304381708187418031819343918091509195419031) = box27758_5_gram59_run0 :=
  box27758_5_gram59_run0_eq

private def box27758_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram59_run0 0 0 4 6 (-80538210389192) false).map Grid.toRows)
private def box27758_5_gram59_left : Option (Grid 12) := box27758_5_gram59_leftRows.map Grid.ofRows
private theorem box27758_5_gram59_left_eq : splitChild? row27758Orientation.signs box27758_5_gram59_run0 0 0 4 6 (-80538210389192) false = box27758_5_gram59_left := by decide +kernel

private def box27758_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram59_run0 0 0 4 6 (-80538210389192) true).map Grid.toRows)
private def box27758_5_gram59_right : Option (Grid 12) := box27758_5_gram59_rightRows.map Grid.ofRows
private theorem box27758_5_gram59_right_eq : splitChild? row27758Orientation.signs box27758_5_gram59_run0 0 0 4 6 (-80538210389192) true = box27758_5_gram59_right := by decide +kernel

private def box27758_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram59_left.bind (run row27758Orientation.signs 12 0xa261a1656574759497648261864176212160762061946094))).map Grid.toRows)
private def box27758_5_gram60_run0 : Option (Grid 12) := box27758_5_gram60_run0Rows.map Grid.ofRows
private theorem box27758_5_gram60_run0_eq : (box27758_5_gram59_left.bind (run row27758Orientation.signs 12 0xa261a1656574759497648261864176212160762061946094)) = box27758_5_gram60_run0 := by decide +kernel

private theorem box27758_5_gram60_run : box27758_5_gram59_left.bind (run row27758Orientation.signs 12 0xa261a1656574759497648261864176212160762061946094) = box27758_5_gram60_run0 :=
  box27758_5_gram60_run0_eq

private def box27758_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram60_run0 0 0 1 9 (137277678458088) false).map Grid.toRows)
private def box27758_5_gram60_left : Option (Grid 12) := box27758_5_gram60_leftRows.map Grid.ofRows
private theorem box27758_5_gram60_left_eq : splitChild? row27758Orientation.signs box27758_5_gram60_run0 0 0 1 9 (137277678458088) false = box27758_5_gram60_left := by decide +kernel

private def box27758_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram60_run0 0 0 1 9 (137277678458088) true).map Grid.toRows)
private def box27758_5_gram60_right : Option (Grid 12) := box27758_5_gram60_rightRows.map Grid.ofRows
private theorem box27758_5_gram60_right_eq : splitChild? row27758Orientation.signs box27758_5_gram60_run0 0 0 1 9 (137277678458088) true = box27758_5_gram60_right := by decide +kernel

private def box27758_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram60_left.bind (run row27758Orientation.signs 29 0xa841a460a160a450a085a1656094a0846574a0628091a461a06185414031a82176212160a1656594619460948493819365434391509195419031))).map Grid.toRows)
private def box27758_5_gram61_run0 : Option (Grid 12) := box27758_5_gram61_run0Rows.map Grid.ofRows
private theorem box27758_5_gram61_run0_eq : (box27758_5_gram60_left.bind (run row27758Orientation.signs 29 0xa841a460a160a450a085a1656094a0846574a0628091a461a06185414031a82176212160a1656594619460948493819365434391509195419031)) = box27758_5_gram61_run0 := by decide +kernel

private theorem box27758_5_gram61_run : box27758_5_gram60_left.bind (run row27758Orientation.signs 29 0xa841a460a160a450a085a1656094a0846574a0628091a461a06185414031a82176212160a1656594619460948493819365434391509195419031) = box27758_5_gram61_run0 :=
  box27758_5_gram61_run0_eq

def box27758_5_gram61 : Tree 12 := .close 29 0xa841a460a160a450a085a1656094a0846574a0628091a461a06185414031a82176212160a1656594619460948493819365434391509195419031
private theorem box27758_5_gram61_checked : box27758_5_gram61.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram60_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram61_run (by decide +kernel)

private def box27758_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram60_right.bind (run row27758Orientation.signs 20 0x108381a28072a16282a1a28170818271a261874180312180a1656594619481936543804343919541))).map Grid.toRows)
private def box27758_5_gram62_run0 : Option (Grid 12) := box27758_5_gram62_run0Rows.map Grid.ofRows
private theorem box27758_5_gram62_run0_eq : (box27758_5_gram60_right.bind (run row27758Orientation.signs 20 0x108381a28072a16282a1a28170818271a261874180312180a1656594619481936543804343919541)) = box27758_5_gram62_run0 := by decide +kernel

private theorem box27758_5_gram62_run : box27758_5_gram60_right.bind (run row27758Orientation.signs 20 0x108381a28072a16282a1a28170818271a261874180312180a1656594619481936543804343919541) = box27758_5_gram62_run0 :=
  box27758_5_gram62_run0_eq

def box27758_5_gram62 : Tree 12 := .close 20 0x108381a28072a16282a1a28170818271a261874180312180a1656594619481936543804343919541
private theorem box27758_5_gram62_checked : box27758_5_gram62.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram60_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram62_run (by decide +kernel)

def box27758_5_gram60 : Tree 12 := .split 12 0xa261a1656574759497648261864176212160762061946094 1 9 (137277678458088) box27758_5_gram61 box27758_5_gram62
private theorem box27758_5_gram60_checked : box27758_5_gram60.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram60_run box27758_5_gram60_left_eq box27758_5_gram60_right_eq box27758_5_gram61_checked box27758_5_gram62_checked

private def box27758_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram59_right.bind (run row27758Orientation.signs 12 0xa950a061a1656593a0628261864165412160639461946094))).map Grid.toRows)
private def box27758_5_gram63_run0 : Option (Grid 12) := box27758_5_gram63_run0Rows.map Grid.ofRows
private theorem box27758_5_gram63_run0_eq : (box27758_5_gram59_right.bind (run row27758Orientation.signs 12 0xa950a061a1656593a0628261864165412160639461946094)) = box27758_5_gram63_run0 := by decide +kernel

private theorem box27758_5_gram63_run : box27758_5_gram59_right.bind (run row27758Orientation.signs 12 0xa950a061a1656593a0628261864165412160639461946094) = box27758_5_gram63_run0 :=
  box27758_5_gram63_run0_eq

private def box27758_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram63_run0 0 0 1 9 (137277678458088) false).map Grid.toRows)
private def box27758_5_gram63_left : Option (Grid 12) := box27758_5_gram63_leftRows.map Grid.ofRows
private theorem box27758_5_gram63_left_eq : splitChild? row27758Orientation.signs box27758_5_gram63_run0 0 0 1 9 (137277678458088) false = box27758_5_gram63_left := by decide +kernel

private def box27758_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram63_run0 0 0 1 9 (137277678458088) true).map Grid.toRows)
private def box27758_5_gram63_right : Option (Grid 12) := box27758_5_gram63_rightRows.map Grid.ofRows
private theorem box27758_5_gram63_right_eq : splitChild? row27758Orientation.signs box27758_5_gram63_run0 0 0 1 9 (137277678458088) true = box27758_5_gram63_right := by decide +kernel

private def box27758_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram63_left.bind (run row27758Orientation.signs 21 0x41a5a185a184a861a45085baa896a495a165869465946194b58485938493819365434391509195419031))).map Grid.toRows)
private def box27758_5_gram64_run0 : Option (Grid 12) := box27758_5_gram64_run0Rows.map Grid.ofRows
private theorem box27758_5_gram64_run0_eq : (box27758_5_gram63_left.bind (run row27758Orientation.signs 21 0x41a5a185a184a861a45085baa896a495a165869465946194b58485938493819365434391509195419031)) = box27758_5_gram64_run0 := by decide +kernel

private theorem box27758_5_gram64_run : box27758_5_gram63_left.bind (run row27758Orientation.signs 21 0x41a5a185a184a861a45085baa896a495a165869465946194b58485938493819365434391509195419031) = box27758_5_gram64_run0 :=
  box27758_5_gram64_run0_eq

def box27758_5_gram64 : Tree 12 := .close 21 0x41a5a185a184a861a45085baa896a495a165869465946194b58485938493819365434391509195419031
private theorem box27758_5_gram64_checked : box27758_5_gram64.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram63_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram64_run (by decide +kernel)

private def box27758_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram63_right.bind (run row27758Orientation.signs 21 0x806286a182a1a2818271a861a261a84186412180a495a165619461846593849381936543804343919541))).map Grid.toRows)
private def box27758_5_gram65_run0 : Option (Grid 12) := box27758_5_gram65_run0Rows.map Grid.ofRows
private theorem box27758_5_gram65_run0_eq : (box27758_5_gram63_right.bind (run row27758Orientation.signs 21 0x806286a182a1a2818271a861a261a84186412180a495a165619461846593849381936543804343919541)) = box27758_5_gram65_run0 := by decide +kernel

private theorem box27758_5_gram65_run : box27758_5_gram63_right.bind (run row27758Orientation.signs 21 0x806286a182a1a2818271a861a261a84186412180a495a165619461846593849381936543804343919541) = box27758_5_gram65_run0 :=
  box27758_5_gram65_run0_eq

def box27758_5_gram65 : Tree 12 := .close 21 0x806286a182a1a2818271a861a261a84186412180a495a165619461846593849381936543804343919541
private theorem box27758_5_gram65_checked : box27758_5_gram65.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram63_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram65_run (by decide +kernel)

def box27758_5_gram63 : Tree 12 := .split 12 0xa950a061a1656593a0628261864165412160639461946094 1 9 (137277678458088) box27758_5_gram64 box27758_5_gram65
private theorem box27758_5_gram63_checked : box27758_5_gram63.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram59_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram63_run box27758_5_gram63_left_eq box27758_5_gram63_right_eq box27758_5_gram64_checked box27758_5_gram65_checked

def box27758_5_gram59 : Tree 12 := .split 13 0x5341403182304381708187418031819343918091509195419031 4 6 (-80538210389192) box27758_5_gram60 box27758_5_gram63
private theorem box27758_5_gram59_checked : box27758_5_gram59.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram58_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram59_run box27758_5_gram59_left_eq box27758_5_gram59_right_eq box27758_5_gram60_checked box27758_5_gram63_checked

private def box27758_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram58_right.bind (run row27758Orientation.signs 32 0x61a565747563a1828271a261826176212180a1656184736465936543826153418490216086408230762063946094618460844381708140818741803184906194819386438043439195419031))).map Grid.toRows)
private def box27758_5_gram66_run0 : Option (Grid 12) := box27758_5_gram66_run0Rows.map Grid.ofRows
private theorem box27758_5_gram66_run0_eq : (box27758_5_gram58_right.bind (run row27758Orientation.signs 32 0x61a565747563a1828271a261826176212180a1656184736465936543826153418490216086408230762063946094618460844381708140818741803184906194819386438043439195419031)) = box27758_5_gram66_run0 := by decide +kernel

private def box27758_5_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram66_run0.bind (run row27758Orientation.signs 6 0x61a565747563a1828271a261))).map Grid.toRows)
private def box27758_5_gram66_run32 : Option (Grid 12) := box27758_5_gram66_run32Rows.map Grid.ofRows
private theorem box27758_5_gram66_run32_eq : (box27758_5_gram66_run0.bind (run row27758Orientation.signs 6 0x61a565747563a1828271a261)) = box27758_5_gram66_run32 := by decide +kernel

private theorem box27758_5_gram66_run : box27758_5_gram58_right.bind (run row27758Orientation.signs 38 0x61a565747563a1828271a261826176212180a1656184736465936543826153418490216086408230762063946094618460844381708140818741803184906194819386438043439195419031) = box27758_5_gram66_run32 :=
  run_from_eq row27758Orientation.signs 32 6 0x61a565747563a1828271a261826176212180a1656184736465936543826153418490216086408230762063946094618460844381708140818741803184906194819386438043439195419031 box27758_5_gram66_run0_eq (box27758_5_gram66_run32_eq)

def box27758_5_gram66 : Tree 12 := .close 38 0x61a565747563a1828271a261826176212180a1656184736465936543826153418490216086408230762063946094618460844381708140818741803184906194819386438043439195419031
private theorem box27758_5_gram66_checked : box27758_5_gram66.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram58_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram66_run (by decide +kernel)

def box27758_5_gram58 : Tree 12 := .split 0 0x0 1 9 (147095795618377) box27758_5_gram59 box27758_5_gram66
private theorem box27758_5_gram58_checked : box27758_5_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram58_run box27758_5_gram58_left_eq box27758_5_gram58_right_eq box27758_5_gram59_checked box27758_5_gram66_checked

def box27758_5_gram50 : Tree 12 := .split 5 0x40317381438181934391 4 6 (-91944236588366) box27758_5_gram51 box27758_5_gram58
private theorem box27758_5_gram50_checked : box27758_5_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram50_run box27758_5_gram50_left_eq box27758_5_gram50_right_eq box27758_5_gram51_checked box27758_5_gram58_checked

private def box27758_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram49_right.bind (run row27758Orientation.signs 22 0x6593438153418490321060944381408184902160823060844081803184906194819380938043439195419031))).map Grid.toRows)
private def box27758_5_gram67_run0 : Option (Grid 12) := box27758_5_gram67_run0Rows.map Grid.ofRows
private theorem box27758_5_gram67_run0_eq : (box27758_5_gram49_right.bind (run row27758Orientation.signs 22 0x6593438153418490321060944381408184902160823060844081803184906194819380938043439195419031)) = box27758_5_gram67_run0 := by decide +kernel

private theorem box27758_5_gram67_run : box27758_5_gram49_right.bind (run row27758Orientation.signs 22 0x6593438153418490321060944381408184902160823060844081803184906194819380938043439195419031) = box27758_5_gram67_run0 :=
  box27758_5_gram67_run0_eq

private def box27758_5_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram67_run0 0 0 4 6 (-91944236588366) false).map Grid.toRows)
private def box27758_5_gram67_left : Option (Grid 12) := box27758_5_gram67_leftRows.map Grid.ofRows
private theorem box27758_5_gram67_left_eq : splitChild? row27758Orientation.signs box27758_5_gram67_run0 0 0 4 6 (-91944236588366) false = box27758_5_gram67_left := by decide +kernel

private def box27758_5_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram67_run0 0 0 4 6 (-91944236588366) true).map Grid.toRows)
private def box27758_5_gram67_right : Option (Grid 12) := box27758_5_gram67_rightRows.map Grid.ofRows
private theorem box27758_5_gram67_right_eq : splitChild? row27758Orientation.signs box27758_5_gram67_run0 0 0 4 6 (-91944236588366) true = box27758_5_gram67_right := by decide +kernel

private def box27758_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram67_left.bind (run row27758Orientation.signs 1 0x6194))).map Grid.toRows)
private def box27758_5_gram68_run0 : Option (Grid 12) := box27758_5_gram68_run0Rows.map Grid.ofRows
private theorem box27758_5_gram68_run0_eq : (box27758_5_gram67_left.bind (run row27758Orientation.signs 1 0x6194)) = box27758_5_gram68_run0 := by decide +kernel

private theorem box27758_5_gram68_run : box27758_5_gram67_left.bind (run row27758Orientation.signs 1 0x6194) = box27758_5_gram68_run0 :=
  box27758_5_gram68_run0_eq

private def box27758_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram68_run0 0 0 1 9 (186368264259532) false).map Grid.toRows)
private def box27758_5_gram68_left : Option (Grid 12) := box27758_5_gram68_leftRows.map Grid.ofRows
private theorem box27758_5_gram68_left_eq : splitChild? row27758Orientation.signs box27758_5_gram68_run0 0 0 1 9 (186368264259532) false = box27758_5_gram68_left := by decide +kernel

private def box27758_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram68_run0 0 0 1 9 (186368264259532) true).map Grid.toRows)
private def box27758_5_gram68_right : Option (Grid 12) := box27758_5_gram68_rightRows.map Grid.ofRows
private theorem box27758_5_gram68_right_eq : splitChild? row27758Orientation.signs box27758_5_gram68_run0 0 0 1 9 (186368264259532) true = box27758_5_gram68_right := by decide +kernel

private def box27758_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram68_left.bind (run row27758Orientation.signs 32 0x71b8b1a5b593b193a18282718761a26182617621b9802180b398a165b984b18465434381826153418490b4802160864060946184b083b07243817081408187418031849081939031))).map Grid.toRows)
private def box27758_5_gram69_run0 : Option (Grid 12) := box27758_5_gram69_run0Rows.map Grid.ofRows
private theorem box27758_5_gram69_run0_eq : (box27758_5_gram68_left.bind (run row27758Orientation.signs 32 0x71b8b1a5b593b193a18282718761a26182617621b9802180b398a165b984b18465434381826153418490b4802160864060946184b083b07243817081408187418031849081939031)) = box27758_5_gram69_run0 := by decide +kernel

private def box27758_5_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram69_run0.bind (run row27758Orientation.signs 4 0x71b8b1a5b593b193))).map Grid.toRows)
private def box27758_5_gram69_run32 : Option (Grid 12) := box27758_5_gram69_run32Rows.map Grid.ofRows
private theorem box27758_5_gram69_run32_eq : (box27758_5_gram69_run0.bind (run row27758Orientation.signs 4 0x71b8b1a5b593b193)) = box27758_5_gram69_run32 := by decide +kernel

private theorem box27758_5_gram69_run : box27758_5_gram68_left.bind (run row27758Orientation.signs 36 0x71b8b1a5b593b193a18282718761a26182617621b9802180b398a165b984b18465434381826153418490b4802160864060946184b083b07243817081408187418031849081939031) = box27758_5_gram69_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0x71b8b1a5b593b193a18282718761a26182617621b9802180b398a165b984b18465434381826153418490b4802160864060946184b083b07243817081408187418031849081939031 box27758_5_gram69_run0_eq (box27758_5_gram69_run32_eq)

def box27758_5_gram69 : Tree 12 := .close 36 0x71b8b1a5b593b193a18282718761a26182617621b9802180b398a165b984b18465434381826153418490b4802160864060946184b083b07243817081408187418031849081939031
private theorem box27758_5_gram69_checked : box27758_5_gram69.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram68_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram69_run (by decide +kernel)

private def box27758_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram68_right.bind (run row27758Orientation.signs 32 0x63a56394a3844381a861a361a4515341a821a321849021803210a396a986a186a165a2618261a351a841654121608640a465a1656594619460946184608481938093439195419031))).map Grid.toRows)
private def box27758_5_gram70_run0 : Option (Grid 12) := box27758_5_gram70_run0Rows.map Grid.ofRows
private theorem box27758_5_gram70_run0_eq : (box27758_5_gram68_right.bind (run row27758Orientation.signs 32 0x63a56394a3844381a861a361a4515341a821a321849021803210a396a986a186a165a2618261a351a841654121608640a465a1656594619460946184608481938093439195419031)) = box27758_5_gram70_run0 := by decide +kernel

private def box27758_5_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram70_run0.bind (run row27758Orientation.signs 4 0x63a56394a3844381))).map Grid.toRows)
private def box27758_5_gram70_run32 : Option (Grid 12) := box27758_5_gram70_run32Rows.map Grid.ofRows
private theorem box27758_5_gram70_run32_eq : (box27758_5_gram70_run0.bind (run row27758Orientation.signs 4 0x63a56394a3844381)) = box27758_5_gram70_run32 := by decide +kernel

private theorem box27758_5_gram70_run : box27758_5_gram68_right.bind (run row27758Orientation.signs 36 0x63a56394a3844381a861a361a4515341a821a321849021803210a396a986a186a165a2618261a351a841654121608640a465a1656594619460946184608481938093439195419031) = box27758_5_gram70_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0x63a56394a3844381a861a361a4515341a821a321849021803210a396a986a186a165a2618261a351a841654121608640a465a1656594619460946184608481938093439195419031 box27758_5_gram70_run0_eq (box27758_5_gram70_run32_eq)

def box27758_5_gram70 : Tree 12 := .close 36 0x63a56394a3844381a861a361a4515341a821a321849021803210a396a986a186a165a2618261a351a841654121608640a465a1656594619460946184608481938093439195419031
private theorem box27758_5_gram70_checked : box27758_5_gram70.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram68_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram70_run (by decide +kernel)

def box27758_5_gram68 : Tree 12 := .split 1 0x6194 1 9 (186368264259532) box27758_5_gram69 box27758_5_gram70
private theorem box27758_5_gram68_checked : box27758_5_gram68.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram67_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram68_run box27758_5_gram68_left_eq box27758_5_gram68_right_eq box27758_5_gram69_checked box27758_5_gram70_checked

private def box27758_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram67_right.bind (run row27758Orientation.signs 32 0x84a686a5a485a861a45165a885a6a18686a5a16585936593a86165415341a8212130321043968296a1656394618492646593925342814361a261826152613261654153414260216086404396a1656394619460946184608465438640))).map Grid.toRows)
private def box27758_5_gram71_run0 : Option (Grid 12) := box27758_5_gram71_run0Rows.map Grid.ofRows
private theorem box27758_5_gram71_run0_eq : (box27758_5_gram67_right.bind (run row27758Orientation.signs 32 0x84a686a5a485a861a45165a885a6a18686a5a16585936593a86165415341a8212130321043968296a1656394618492646593925342814361a261826152613261654153414260216086404396a1656394619460946184608465438640)) = box27758_5_gram71_run0 := by decide +kernel

private def box27758_5_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram71_run0.bind (run row27758Orientation.signs 14 0x84a686a5a485a861a45165a885a6a18686a5a16585936593a8616541))).map Grid.toRows)
private def box27758_5_gram71_run32 : Option (Grid 12) := box27758_5_gram71_run32Rows.map Grid.ofRows
private theorem box27758_5_gram71_run32_eq : (box27758_5_gram71_run0.bind (run row27758Orientation.signs 14 0x84a686a5a485a861a45165a885a6a18686a5a16585936593a8616541)) = box27758_5_gram71_run32 := by decide +kernel

private theorem box27758_5_gram71_run : box27758_5_gram67_right.bind (run row27758Orientation.signs 46 0x84a686a5a485a861a45165a885a6a18686a5a16585936593a86165415341a8212130321043968296a1656394618492646593925342814361a261826152613261654153414260216086404396a1656394619460946184608465438640) = box27758_5_gram71_run32 :=
  run_from_eq row27758Orientation.signs 32 14 0x84a686a5a485a861a45165a885a6a18686a5a16585936593a86165415341a8212130321043968296a1656394618492646593925342814361a261826152613261654153414260216086404396a1656394619460946184608465438640 box27758_5_gram71_run0_eq (box27758_5_gram71_run32_eq)

def box27758_5_gram71 : Tree 12 := .close 46 0x84a686a5a485a861a45165a885a6a18686a5a16585936593a86165415341a8212130321043968296a1656394618492646593925342814361a261826152613261654153414260216086404396a1656394619460946184608465438640
private theorem box27758_5_gram71_checked : box27758_5_gram71.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram67_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram71_run (by decide +kernel)

def box27758_5_gram67 : Tree 12 := .split 22 0x6593438153418490321060944381408184902160823060844081803184906194819380938043439195419031 4 6 (-91944236588366) box27758_5_gram68 box27758_5_gram71
private theorem box27758_5_gram67_checked : box27758_5_gram67.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram49_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram67_run box27758_5_gram67_left_eq box27758_5_gram67_right_eq box27758_5_gram68_checked box27758_5_gram71_checked

def box27758_5_gram49 : Tree 12 := .split 0 0x0 1 9 (166732029938955) box27758_5_gram50 box27758_5_gram67
private theorem box27758_5_gram49_checked : box27758_5_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram48_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram49_run box27758_5_gram49_left_eq box27758_5_gram49_right_eq box27758_5_gram50_checked box27758_5_gram67_checked

private def box27758_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram48_right.bind (run row27758Orientation.signs 1 0x4396))).map Grid.toRows)
private def box27758_5_gram72_run0 : Option (Grid 12) := box27758_5_gram72_run0Rows.map Grid.ofRows
private theorem box27758_5_gram72_run0_eq : (box27758_5_gram48_right.bind (run row27758Orientation.signs 1 0x4396)) = box27758_5_gram72_run0 := by decide +kernel

private theorem box27758_5_gram72_run : box27758_5_gram48_right.bind (run row27758Orientation.signs 1 0x4396) = box27758_5_gram72_run0 :=
  box27758_5_gram72_run0_eq

private def box27758_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram72_run0 0 0 1 9 (166732029938955) false).map Grid.toRows)
private def box27758_5_gram72_left : Option (Grid 12) := box27758_5_gram72_leftRows.map Grid.ofRows
private theorem box27758_5_gram72_left_eq : splitChild? row27758Orientation.signs box27758_5_gram72_run0 0 0 1 9 (166732029938955) false = box27758_5_gram72_left := by decide +kernel

private def box27758_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram72_run0 0 0 1 9 (166732029938955) true).map Grid.toRows)
private def box27758_5_gram72_right : Option (Grid 12) := box27758_5_gram72_rightRows.map Grid.ofRows
private theorem box27758_5_gram72_right_eq : splitChild? row27758Orientation.signs box27758_5_gram72_run0 0 0 1 9 (166732029938955) true = box27758_5_gram72_right := by decide +kernel

private def box27758_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram72_left.bind (run row27758Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27758_5_gram73_run0 : Option (Grid 12) := box27758_5_gram73_run0Rows.map Grid.ofRows
private theorem box27758_5_gram73_run0_eq : (box27758_5_gram72_left.bind (run row27758Orientation.signs 1 0x4391)) = box27758_5_gram73_run0 := by decide +kernel

private theorem box27758_5_gram73_run : box27758_5_gram72_left.bind (run row27758Orientation.signs 1 0x4391) = box27758_5_gram73_run0 :=
  box27758_5_gram73_run0_eq

private def box27758_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram73_run0 0 0 4 6 (-46320131791668) false).map Grid.toRows)
private def box27758_5_gram73_left : Option (Grid 12) := box27758_5_gram73_leftRows.map Grid.ofRows
private theorem box27758_5_gram73_left_eq : splitChild? row27758Orientation.signs box27758_5_gram73_run0 0 0 4 6 (-46320131791668) false = box27758_5_gram73_left := by decide +kernel

private def box27758_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram73_run0 0 0 4 6 (-46320131791668) true).map Grid.toRows)
private def box27758_5_gram73_right : Option (Grid 12) := box27758_5_gram73_rightRows.map Grid.ofRows
private theorem box27758_5_gram73_right_eq : splitChild? row27758Orientation.signs box27758_5_gram73_run0 0 0 4 6 (-46320131791668) true = box27758_5_gram73_right := by decide +kernel

private def box27758_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram73_left.bind (run row27758Orientation.signs 4 0x5341403143966194))).map Grid.toRows)
private def box27758_5_gram74_run0 : Option (Grid 12) := box27758_5_gram74_run0Rows.map Grid.ofRows
private theorem box27758_5_gram74_run0_eq : (box27758_5_gram73_left.bind (run row27758Orientation.signs 4 0x5341403143966194)) = box27758_5_gram74_run0 := by decide +kernel

private theorem box27758_5_gram74_run : box27758_5_gram73_left.bind (run row27758Orientation.signs 4 0x5341403143966194) = box27758_5_gram74_run0 :=
  box27758_5_gram74_run0_eq

private def box27758_5_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram74_run0 0 0 1 9 (147095795618377) false).map Grid.toRows)
private def box27758_5_gram74_left : Option (Grid 12) := box27758_5_gram74_leftRows.map Grid.ofRows
private theorem box27758_5_gram74_left_eq : splitChild? row27758Orientation.signs box27758_5_gram74_run0 0 0 1 9 (147095795618377) false = box27758_5_gram74_left := by decide +kernel

private def box27758_5_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram74_run0 0 0 1 9 (147095795618377) true).map Grid.toRows)
private def box27758_5_gram74_right : Option (Grid 12) := box27758_5_gram74_rightRows.map Grid.ofRows
private theorem box27758_5_gram74_right_eq : splitChild? row27758Orientation.signs box27758_5_gram74_run0 0 0 1 9 (147095795618377) true = box27758_5_gram74_right := by decide +kernel

private def box27758_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram74_left.bind (run row27758Orientation.signs 32 0x905495839053508185baa861a840a062a461a0618031a16586946094b58461848593659384936543804360435341403143968694639484938193439150919541))).map Grid.toRows)
private def box27758_5_gram75_run0 : Option (Grid 12) := box27758_5_gram75_run0Rows.map Grid.ofRows
private theorem box27758_5_gram75_run0_eq : (box27758_5_gram74_left.bind (run row27758Orientation.signs 32 0x905495839053508185baa861a840a062a461a0618031a16586946094b58461848593659384936543804360435341403143968694639484938193439150919541)) = box27758_5_gram75_run0 := by decide +kernel

private theorem box27758_5_gram75_run : box27758_5_gram74_left.bind (run row27758Orientation.signs 32 0x905495839053508185baa861a840a062a461a0618031a16586946094b58461848593659384936543804360435341403143968694639484938193439150919541) = box27758_5_gram75_run0 :=
  box27758_5_gram75_run0_eq

def box27758_5_gram75 : Tree 12 := .close 32 0x905495839053508185baa861a840a062a461a0618031a16586946094b58461848593659384936543804360435341403143968694639484938193439150919541
private theorem box27758_5_gram75_checked : box27758_5_gram75.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram74_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram75_run (by decide +kernel)

private def box27758_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram74_right.bind (run row27758Orientation.signs 19 0xa281a261826186412160a1656194609461846084659384938193654391438043439195419031))).map Grid.toRows)
private def box27758_5_gram76_run0 : Option (Grid 12) := box27758_5_gram76_run0Rows.map Grid.ofRows
private theorem box27758_5_gram76_run0_eq : (box27758_5_gram74_right.bind (run row27758Orientation.signs 19 0xa281a261826186412160a1656194609461846084659384938193654391438043439195419031)) = box27758_5_gram76_run0 := by decide +kernel

private theorem box27758_5_gram76_run : box27758_5_gram74_right.bind (run row27758Orientation.signs 19 0xa281a261826186412160a1656194609461846084659384938193654391438043439195419031) = box27758_5_gram76_run0 :=
  box27758_5_gram76_run0_eq

def box27758_5_gram76 : Tree 12 := .close 19 0xa281a261826186412160a1656194609461846084659384938193654391438043439195419031
private theorem box27758_5_gram76_checked : box27758_5_gram76.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram74_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram76_run (by decide +kernel)

def box27758_5_gram74 : Tree 12 := .split 4 0x5341403143966194 1 9 (147095795618377) box27758_5_gram75 box27758_5_gram76
private theorem box27758_5_gram74_checked : box27758_5_gram74.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram73_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram74_run box27758_5_gram74_left_eq box27758_5_gram74_right_eq box27758_5_gram75_checked box27758_5_gram76_checked

private def box27758_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram73_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_5_gram77_run0 : Option (Grid 12) := box27758_5_gram77_run0Rows.map Grid.ofRows
private theorem box27758_5_gram77_run0_eq : (box27758_5_gram73_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_5_gram77_run0 := by decide +kernel

private theorem box27758_5_gram77_run : box27758_5_gram73_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_5_gram77_run0 :=
  box27758_5_gram77_run0_eq

def box27758_5_gram77 : Tree 12 := .close 2 0x94314396
private theorem box27758_5_gram77_checked : box27758_5_gram77.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram73_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram77_run (by decide +kernel)

def box27758_5_gram73 : Tree 12 := .split 1 0x4391 4 6 (-46320131791668) box27758_5_gram74 box27758_5_gram77
private theorem box27758_5_gram73_checked : box27758_5_gram73.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram72_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram73_run box27758_5_gram73_left_eq box27758_5_gram73_right_eq box27758_5_gram74_checked box27758_5_gram77_checked

private def box27758_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram72_right.bind (run row27758Orientation.signs 3 0x419391434391))).map Grid.toRows)
private def box27758_5_gram78_run0 : Option (Grid 12) := box27758_5_gram78_run0Rows.map Grid.ofRows
private theorem box27758_5_gram78_run0_eq : (box27758_5_gram72_right.bind (run row27758Orientation.signs 3 0x419391434391)) = box27758_5_gram78_run0 := by decide +kernel

private theorem box27758_5_gram78_run : box27758_5_gram72_right.bind (run row27758Orientation.signs 3 0x419391434391) = box27758_5_gram78_run0 :=
  box27758_5_gram78_run0_eq

def box27758_5_gram78 : Tree 12 := .close 3 0x419391434391
private theorem box27758_5_gram78_checked : box27758_5_gram78.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram72_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram78_run (by decide +kernel)

def box27758_5_gram72 : Tree 12 := .split 1 0x4396 1 9 (166732029938955) box27758_5_gram73 box27758_5_gram78
private theorem box27758_5_gram72_checked : box27758_5_gram72.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram48_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram72_run box27758_5_gram72_left_eq box27758_5_gram72_right_eq box27758_5_gram73_checked box27758_5_gram78_checked

def box27758_5_gram48 : Tree 12 := .split 0 0x0 4 6 (-69132184190017) box27758_5_gram49 box27758_5_gram72
theorem box27758_5_gram48_checked : box27758_5_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram48_run box27758_5_gram48_left_eq box27758_5_gram48_right_eq box27758_5_gram49_checked box27758_5_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
