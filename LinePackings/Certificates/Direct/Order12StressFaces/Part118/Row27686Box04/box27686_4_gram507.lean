module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram507_run : box27686_4_gram506_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram506_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram506_left

private def box27686_4_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram506_left 0 0 1 7 (-39373272796631) false).map Grid.toRows)
private def box27686_4_gram507_left : Option (Grid 12) := box27686_4_gram507_leftRows.map Grid.ofRows
private theorem box27686_4_gram507_left_eq : splitChild? row27686Orientation.signs box27686_4_gram506_left 0 0 1 7 (-39373272796631) false = box27686_4_gram507_left := by decide +kernel

private def box27686_4_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram506_left 0 0 1 7 (-39373272796631) true).map Grid.toRows)
private def box27686_4_gram507_right : Option (Grid 12) := box27686_4_gram507_rightRows.map Grid.ofRows
private theorem box27686_4_gram507_right_eq : splitChild? row27686Orientation.signs box27686_4_gram506_left 0 0 1 7 (-39373272796631) true = box27686_4_gram507_right := by decide +kernel

private def box27686_4_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram507_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_4_gram508_run0 : Option (Grid 12) := box27686_4_gram508_run0Rows.map Grid.ofRows
private theorem box27686_4_gram508_run0_eq : (box27686_4_gram507_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_4_gram508_run0 := by decide +kernel

private theorem box27686_4_gram508_run : box27686_4_gram507_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_4_gram508_run0 :=
  box27686_4_gram508_run0_eq

private def box27686_4_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram508_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram508_left : Option (Grid 12) := box27686_4_gram508_leftRows.map Grid.ofRows
private theorem box27686_4_gram508_left_eq : splitChild? row27686Orientation.signs box27686_4_gram508_run0 0 0 1 10 (86612758542120) false = box27686_4_gram508_left := by decide +kernel

private def box27686_4_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram508_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram508_right : Option (Grid 12) := box27686_4_gram508_rightRows.map Grid.ofRows
private theorem box27686_4_gram508_right_eq : splitChild? row27686Orientation.signs box27686_4_gram508_run0 0 0 1 10 (86612758542120) true = box27686_4_gram508_right := by decide +kernel

private def box27686_4_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram508_left.bind (run row27686Orientation.signs 23 0x719898749174978387a184a1874197318490917481939783917398719731917497839180984084a7807387a1a471))).map Grid.toRows)
private def box27686_4_gram509_run0 : Option (Grid 12) := box27686_4_gram509_run0Rows.map Grid.ofRows
private theorem box27686_4_gram509_run0_eq : (box27686_4_gram508_left.bind (run row27686Orientation.signs 23 0x719898749174978387a184a1874197318490917481939783917398719731917497839180984084a7807387a1a471)) = box27686_4_gram509_run0 := by decide +kernel

private theorem box27686_4_gram509_run : box27686_4_gram508_left.bind (run row27686Orientation.signs 23 0x719898749174978387a184a1874197318490917481939783917398719731917497839180984084a7807387a1a471) = box27686_4_gram509_run0 :=
  box27686_4_gram509_run0_eq

def box27686_4_gram509 : Tree 12 := .close 23 0x719898749174978387a184a1874197318490917481939783917398719731917497839180984084a7807387a1a471
private theorem box27686_4_gram509_checked : box27686_4_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram508_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram509_run (by decide +kernel)

private def box27686_4_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram508_right.bind (run row27686Orientation.signs 18 0x917497839871973191749173978398404031849384734371983043a7807387a1a471a371))).map Grid.toRows)
private def box27686_4_gram510_run0 : Option (Grid 12) := box27686_4_gram510_run0Rows.map Grid.ofRows
private theorem box27686_4_gram510_run0_eq : (box27686_4_gram508_right.bind (run row27686Orientation.signs 18 0x917497839871973191749173978398404031849384734371983043a7807387a1a471a371)) = box27686_4_gram510_run0 := by decide +kernel

private theorem box27686_4_gram510_run : box27686_4_gram508_right.bind (run row27686Orientation.signs 18 0x917497839871973191749173978398404031849384734371983043a7807387a1a471a371) = box27686_4_gram510_run0 :=
  box27686_4_gram510_run0_eq

private def box27686_4_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram510_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram510_left : Option (Grid 12) := box27686_4_gram510_leftRows.map Grid.ofRows
private theorem box27686_4_gram510_left_eq : splitChild? row27686Orientation.signs box27686_4_gram510_run0 0 0 3 7 (71572960896630) false = box27686_4_gram510_left := by decide +kernel

private def box27686_4_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram510_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram510_right : Option (Grid 12) := box27686_4_gram510_rightRows.map Grid.ofRows
private theorem box27686_4_gram510_right_eq : splitChild? row27686Orientation.signs box27686_4_gram510_run0 0 0 3 7 (71572960896630) true = box27686_4_gram510_right := by decide +kernel

private def box27686_4_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram510_left.bind (run row27686Orientation.signs 31 0x52b6b573b273527375a1b78187413270b398b198b79471947094b184b1938193917384909810b39891749783807387a18193917398109174978380737031))).map Grid.toRows)
private def box27686_4_gram511_run0 : Option (Grid 12) := box27686_4_gram511_run0Rows.map Grid.ofRows
private theorem box27686_4_gram511_run0_eq : (box27686_4_gram510_left.bind (run row27686Orientation.signs 31 0x52b6b573b273527375a1b78187413270b398b198b79471947094b184b1938193917384909810b39891749783807387a18193917398109174978380737031)) = box27686_4_gram511_run0 := by decide +kernel

private theorem box27686_4_gram511_run : box27686_4_gram510_left.bind (run row27686Orientation.signs 31 0x52b6b573b273527375a1b78187413270b398b198b79471947094b184b1938193917384909810b39891749783807387a18193917398109174978380737031) = box27686_4_gram511_run0 :=
  box27686_4_gram511_run0_eq

def box27686_4_gram511 : Tree 12 := .close 31 0x52b6b573b273527375a1b78187413270b398b198b79471947094b184b1938193917384909810b39891749783807387a18193917398109174978380737031
private theorem box27686_4_gram511_checked : box27686_4_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram510_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram511_run (by decide +kernel)

private def box27686_4_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram510_right.bind (run row27686Orientation.signs 32 0x91a8a987a1877194a97491748174978398739173817387a1a981a481a47187419731849098107194a9749174819397839173807387a184a18791a48197319031403184a0849098109174819397839173a0738073a0729871a371437197317031))).map Grid.toRows)
private def box27686_4_gram512_run0 : Option (Grid 12) := box27686_4_gram512_run0Rows.map Grid.ofRows
private theorem box27686_4_gram512_run0_eq : (box27686_4_gram510_right.bind (run row27686Orientation.signs 32 0x91a8a987a1877194a97491748174978398739173817387a1a981a481a47187419731849098107194a9749174819397839173807387a184a18791a48197319031403184a0849098109174819397839173a0738073a0729871a371437197317031)) = box27686_4_gram512_run0 := by decide +kernel

private def box27686_4_gram512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram512_run0.bind (run row27686Orientation.signs 16 0x91a8a987a1877194a97491748174978398739173817387a1a981a481a4718741))).map Grid.toRows)
private def box27686_4_gram512_run32 : Option (Grid 12) := box27686_4_gram512_run32Rows.map Grid.ofRows
private theorem box27686_4_gram512_run32_eq : (box27686_4_gram512_run0.bind (run row27686Orientation.signs 16 0x91a8a987a1877194a97491748174978398739173817387a1a981a481a4718741)) = box27686_4_gram512_run32 := by decide +kernel

private theorem box27686_4_gram512_run : box27686_4_gram510_right.bind (run row27686Orientation.signs 48 0x91a8a987a1877194a97491748174978398739173817387a1a981a481a47187419731849098107194a9749174819397839173807387a184a18791a48197319031403184a0849098109174819397839173a0738073a0729871a371437197317031) = box27686_4_gram512_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x91a8a987a1877194a97491748174978398739173817387a1a981a481a47187419731849098107194a9749174819397839173807387a184a18791a48197319031403184a0849098109174819397839173a0738073a0729871a371437197317031 box27686_4_gram512_run0_eq (box27686_4_gram512_run32_eq)

def box27686_4_gram512 : Tree 12 := .close 48 0x91a8a987a1877194a97491748174978398739173817387a1a981a481a47187419731849098107194a9749174819397839173807387a184a18791a48197319031403184a0849098109174819397839173a0738073a0729871a371437197317031
private theorem box27686_4_gram512_checked : box27686_4_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram510_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram512_run (by decide +kernel)

def box27686_4_gram510 : Tree 12 := .split 18 0x917497839871973191749173978398404031849384734371983043a7807387a1a471a371 3 7 (71572960896630) box27686_4_gram511 box27686_4_gram512
private theorem box27686_4_gram510_checked : box27686_4_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram508_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram510_run box27686_4_gram510_left_eq box27686_4_gram510_right_eq box27686_4_gram511_checked box27686_4_gram512_checked

def box27686_4_gram508 : Tree 12 := .split 2 0x84717031 1 10 (86612758542120) box27686_4_gram509 box27686_4_gram510
private theorem box27686_4_gram508_checked : box27686_4_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram507_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram508_run box27686_4_gram508_left_eq box27686_4_gram508_right_eq box27686_4_gram509_checked box27686_4_gram510_checked

private def box27686_4_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram507_right.bind (run row27686Orientation.signs 11 0x92302130321021732130321021303210a2732173a371))).map Grid.toRows)
private def box27686_4_gram513_run0 : Option (Grid 12) := box27686_4_gram513_run0Rows.map Grid.ofRows
private theorem box27686_4_gram513_run0_eq : (box27686_4_gram507_right.bind (run row27686Orientation.signs 11 0x92302130321021732130321021303210a2732173a371)) = box27686_4_gram513_run0 := by decide +kernel

private theorem box27686_4_gram513_run : box27686_4_gram507_right.bind (run row27686Orientation.signs 11 0x92302130321021732130321021303210a2732173a371) = box27686_4_gram513_run0 :=
  box27686_4_gram513_run0_eq

private def box27686_4_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram513_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram513_left : Option (Grid 12) := box27686_4_gram513_leftRows.map Grid.ofRows
private theorem box27686_4_gram513_left_eq : splitChild? row27686Orientation.signs box27686_4_gram513_run0 0 0 1 10 (86612758542120) false = box27686_4_gram513_left := by decide +kernel

private def box27686_4_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram513_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram513_right : Option (Grid 12) := box27686_4_gram513_rightRows.map Grid.ofRows
private theorem box27686_4_gram513_right_eq : splitChild? row27686Orientation.signs box27686_4_gram513_run0 0 0 1 10 (86612758542120) true = box27686_4_gram513_right := by decide +kernel

private def box27686_4_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram513_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_4_gram514_run0 : Option (Grid 12) := box27686_4_gram514_run0Rows.map Grid.ofRows
private theorem box27686_4_gram514_run0_eq : (box27686_4_gram513_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_4_gram514_run0 := by decide +kernel

private theorem box27686_4_gram514_run : box27686_4_gram513_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_4_gram514_run0 :=
  box27686_4_gram514_run0_eq

private def box27686_4_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram514_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram514_left : Option (Grid 12) := box27686_4_gram514_leftRows.map Grid.ofRows
private theorem box27686_4_gram514_left_eq : splitChild? row27686Orientation.signs box27686_4_gram514_run0 0 0 3 7 (71572960896630) false = box27686_4_gram514_left := by decide +kernel

private def box27686_4_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram514_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram514_right : Option (Grid 12) := box27686_4_gram514_rightRows.map Grid.ofRows
private theorem box27686_4_gram514_right_eq : splitChild? row27686Orientation.signs box27686_4_gram514_run0 0 0 3 7 (71572960896630) true = box27686_4_gram514_right := by decide +kernel

private def box27686_4_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram514_left.bind (run row27686Orientation.signs 13 0x3210978398302130321081738073703287a12130321081732173))).map Grid.toRows)
private def box27686_4_gram515_run0 : Option (Grid 12) := box27686_4_gram515_run0Rows.map Grid.ofRows
private theorem box27686_4_gram515_run0_eq : (box27686_4_gram514_left.bind (run row27686Orientation.signs 13 0x3210978398302130321081738073703287a12130321081732173)) = box27686_4_gram515_run0 := by decide +kernel

private theorem box27686_4_gram515_run : box27686_4_gram514_left.bind (run row27686Orientation.signs 13 0x3210978398302130321081738073703287a12130321081732173) = box27686_4_gram515_run0 :=
  box27686_4_gram515_run0_eq

private def box27686_4_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram515_run0 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram515_left : Option (Grid 12) := box27686_4_gram515_leftRows.map Grid.ofRows
private theorem box27686_4_gram515_left_eq : splitChild? row27686Orientation.signs box27686_4_gram515_run0 0 0 1 7 (-27563401360259) false = box27686_4_gram515_left := by decide +kernel

private def box27686_4_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram515_run0 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram515_right : Option (Grid 12) := box27686_4_gram515_rightRows.map Grid.ofRows
private theorem box27686_4_gram515_right_eq : splitChild? row27686Orientation.signs box27686_4_gram515_run0 0 0 1 7 (-27563401360259) true = box27686_4_gram515_right := by decide +kernel

private def box27686_4_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram515_left.bind (run row27686Orientation.signs 32 0x917676a561a5a6956175a965917497839573763287a1957187419731a62161a996b863a886a561a5a685a974917484938193a98397838573a65386537653635284a19871857153714371973191806320981084a743a79174a27352738073607287a175a1a471a37153717031))).map Grid.toRows)
private def box27686_4_gram516_run0 : Option (Grid 12) := box27686_4_gram516_run0Rows.map Grid.ofRows
private theorem box27686_4_gram516_run0_eq : (box27686_4_gram515_left.bind (run row27686Orientation.signs 32 0x917676a561a5a6956175a965917497839573763287a1957187419731a62161a996b863a886a561a5a685a974917484938193a98397838573a65386537653635284a19871857153714371973191806320981084a743a79174a27352738073607287a175a1a471a37153717031)) = box27686_4_gram516_run0 := by decide +kernel

private def box27686_4_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram516_run0.bind (run row27686Orientation.signs 22 0x917676a561a5a6956175a965917497839573763287a1957187419731a62161a996b863a886a561a5a685a974))).map Grid.toRows)
private def box27686_4_gram516_run32 : Option (Grid 12) := box27686_4_gram516_run32Rows.map Grid.ofRows
private theorem box27686_4_gram516_run32_eq : (box27686_4_gram516_run0.bind (run row27686Orientation.signs 22 0x917676a561a5a6956175a965917497839573763287a1957187419731a62161a996b863a886a561a5a685a974)) = box27686_4_gram516_run32 := by decide +kernel

private theorem box27686_4_gram516_run : box27686_4_gram515_left.bind (run row27686Orientation.signs 54 0x917676a561a5a6956175a965917497839573763287a1957187419731a62161a996b863a886a561a5a685a974917484938193a98397838573a65386537653635284a19871857153714371973191806320981084a743a79174a27352738073607287a175a1a471a37153717031) = box27686_4_gram516_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x917676a561a5a6956175a965917497839573763287a1957187419731a62161a996b863a886a561a5a685a974917484938193a98397838573a65386537653635284a19871857153714371973191806320981084a743a79174a27352738073607287a175a1a471a37153717031 box27686_4_gram516_run0_eq (box27686_4_gram516_run32_eq)

def box27686_4_gram516 : Tree 12 := .close 54 0x917676a561a5a6956175a965917497839573763287a1957187419731a62161a996b863a886a561a5a685a974917484938193a98397838573a65386537653635284a19871857153714371973191806320981084a743a79174a27352738073607287a175a1a471a37153717031
private theorem box27686_4_gram516_checked : box27686_4_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram515_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram516_run (by decide +kernel)

private def box27686_4_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram515_right.bind (run row27686Orientation.signs 22 0x2165618261a5a6858265857382738653635287a18571213063203210527381732173607287a175a153717031))).map Grid.toRows)
private def box27686_4_gram517_run0 : Option (Grid 12) := box27686_4_gram517_run0Rows.map Grid.ofRows
private theorem box27686_4_gram517_run0_eq : (box27686_4_gram515_right.bind (run row27686Orientation.signs 22 0x2165618261a5a6858265857382738653635287a18571213063203210527381732173607287a175a153717031)) = box27686_4_gram517_run0 := by decide +kernel

private theorem box27686_4_gram517_run : box27686_4_gram515_right.bind (run row27686Orientation.signs 22 0x2165618261a5a6858265857382738653635287a18571213063203210527381732173607287a175a153717031) = box27686_4_gram517_run0 :=
  box27686_4_gram517_run0_eq

def box27686_4_gram517 : Tree 12 := .close 22 0x2165618261a5a6858265857382738653635287a18571213063203210527381732173607287a175a153717031
private theorem box27686_4_gram517_checked : box27686_4_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram515_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram517_run (by decide +kernel)

def box27686_4_gram515 : Tree 12 := .split 13 0x3210978398302130321081738073703287a12130321081732173 1 7 (-27563401360259) box27686_4_gram516 box27686_4_gram517
private theorem box27686_4_gram515_checked : box27686_4_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram514_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram515_run box27686_4_gram515_left_eq box27686_4_gram515_right_eq box27686_4_gram516_checked box27686_4_gram517_checked

private def box27686_4_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram514_right.bind (run row27686Orientation.signs 3 0x213032108173))).map Grid.toRows)
private def box27686_4_gram518_run0 : Option (Grid 12) := box27686_4_gram518_run0Rows.map Grid.ofRows
private theorem box27686_4_gram518_run0_eq : (box27686_4_gram514_right.bind (run row27686Orientation.signs 3 0x213032108173)) = box27686_4_gram518_run0 := by decide +kernel

private theorem box27686_4_gram518_run : box27686_4_gram514_right.bind (run row27686Orientation.signs 3 0x213032108173) = box27686_4_gram518_run0 :=
  box27686_4_gram518_run0_eq

private def box27686_4_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram518_run0 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram518_left : Option (Grid 12) := box27686_4_gram518_leftRows.map Grid.ofRows
private theorem box27686_4_gram518_left_eq : splitChild? row27686Orientation.signs box27686_4_gram518_run0 0 0 1 7 (-27563401360259) false = box27686_4_gram518_left := by decide +kernel

private def box27686_4_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram518_run0 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram518_right : Option (Grid 12) := box27686_4_gram518_rightRows.map Grid.ofRows
private theorem box27686_4_gram518_right_eq : splitChild? row27686Orientation.signs box27686_4_gram518_run0 0 0 1 7 (-27563401360259) true = box27686_4_gram518_right := by decide +kernel

private def box27686_4_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram518_left.bind (run row27686Orientation.signs 32 0x73212130321021b8b297b1978265719481939783918385738273817387a1b781857192718741973192a084908640b184a9749174b193819397839173817380736472607287a1987184716451874197319031403184909180b79491748193978352734273217376539843914384a1547153714371403184a084909180327098306320321043a784a52173a0738073607287a175a18571a4715471a37143717031))).map Grid.toRows)
private def box27686_4_gram519_run0 : Option (Grid 12) := box27686_4_gram519_run0Rows.map Grid.ofRows
private theorem box27686_4_gram519_run0_eq : (box27686_4_gram518_left.bind (run row27686Orientation.signs 32 0x73212130321021b8b297b1978265719481939783918385738273817387a1b781857192718741973192a084908640b184a9749174b193819397839173817380736472607287a1987184716451874197319031403184909180b79491748193978352734273217376539843914384a1547153714371403184a084909180327098306320321043a784a52173a0738073607287a175a18571a4715471a37143717031)) = box27686_4_gram519_run0 := by decide +kernel

private def box27686_4_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram519_run0.bind (run row27686Orientation.signs 32 0x73212130321021b8b297b1978265719481939783918385738273817387a1b781857192718741973192a084908640b184a9749174b193819397839173817380736472607287a1987184716451874197319031403184909180b794917481939783))).map Grid.toRows)
private def box27686_4_gram519_run32 : Option (Grid 12) := box27686_4_gram519_run32Rows.map Grid.ofRows
private theorem box27686_4_gram519_run32_eq : (box27686_4_gram519_run0.bind (run row27686Orientation.signs 32 0x73212130321021b8b297b1978265719481939783918385738273817387a1b781857192718741973192a084908640b184a9749174b193819397839173817380736472607287a1987184716451874197319031403184909180b794917481939783)) = box27686_4_gram519_run32 := by decide +kernel

private def box27686_4_gram519_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram519_run32.bind (run row27686Orientation.signs 16 0x73212130321021b8b297b1978265719481939783918385738273817387a1b781))).map Grid.toRows)
private def box27686_4_gram519_run64 : Option (Grid 12) := box27686_4_gram519_run64Rows.map Grid.ofRows
private theorem box27686_4_gram519_run64_eq : (box27686_4_gram519_run32.bind (run row27686Orientation.signs 16 0x73212130321021b8b297b1978265719481939783918385738273817387a1b781)) = box27686_4_gram519_run64 := by decide +kernel

private theorem box27686_4_gram519_run : box27686_4_gram518_left.bind (run row27686Orientation.signs 80 0x73212130321021b8b297b1978265719481939783918385738273817387a1b781857192718741973192a084908640b184a9749174b193819397839173817380736472607287a1987184716451874197319031403184909180b79491748193978352734273217376539843914384a1547153714371403184a084909180327098306320321043a784a52173a0738073607287a175a18571a4715471a37143717031) = box27686_4_gram519_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x73212130321021b8b297b1978265719481939783918385738273817387a1b781857192718741973192a084908640b184a9749174b193819397839173817380736472607287a1987184716451874197319031403184909180b79491748193978352734273217376539843914384a1547153714371403184a084909180327098306320321043a784a52173a0738073607287a175a18571a4715471a37143717031 box27686_4_gram519_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x73212130321021b8b297b1978265719481939783918385738273817387a1b781857192718741973192a084908640b184a9749174b193819397839173817380736472607287a1987184716451874197319031403184909180b794917481939783 box27686_4_gram519_run32_eq (box27686_4_gram519_run64_eq))

def box27686_4_gram519 : Tree 12 := .close 80 0x73212130321021b8b297b1978265719481939783918385738273817387a1b781857192718741973192a084908640b184a9749174b193819397839173817380736472607287a1987184716451874197319031403184909180b79491748193978352734273217376539843914384a1547153714371403184a084909180327098306320321043a784a52173a0738073607287a175a18571a4715471a37143717031
private theorem box27686_4_gram519_checked : box27686_4_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram518_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram519_run (by decide +kernel)

private def box27686_4_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram518_right.bind (run row27686Orientation.signs 32 0x7362768163a8a685617587a186718571a62176212130321061a58173a653765363522130632032105273607287a15371a271213032108173217387a175a1a37176517031))).map Grid.toRows)
private def box27686_4_gram520_run0 : Option (Grid 12) := box27686_4_gram520_run0Rows.map Grid.ofRows
private theorem box27686_4_gram520_run0_eq : (box27686_4_gram518_right.bind (run row27686Orientation.signs 32 0x7362768163a8a685617587a186718571a62176212130321061a58173a653765363522130632032105273607287a15371a271213032108173217387a175a1a37176517031)) = box27686_4_gram520_run0 := by decide +kernel

private def box27686_4_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram520_run0.bind (run row27686Orientation.signs 2 0x73627681))).map Grid.toRows)
private def box27686_4_gram520_run32 : Option (Grid 12) := box27686_4_gram520_run32Rows.map Grid.ofRows
private theorem box27686_4_gram520_run32_eq : (box27686_4_gram520_run0.bind (run row27686Orientation.signs 2 0x73627681)) = box27686_4_gram520_run32 := by decide +kernel

private theorem box27686_4_gram520_run : box27686_4_gram518_right.bind (run row27686Orientation.signs 34 0x7362768163a8a685617587a186718571a62176212130321061a58173a653765363522130632032105273607287a15371a271213032108173217387a175a1a37176517031) = box27686_4_gram520_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x7362768163a8a685617587a186718571a62176212130321061a58173a653765363522130632032105273607287a15371a271213032108173217387a175a1a37176517031 box27686_4_gram520_run0_eq (box27686_4_gram520_run32_eq)

def box27686_4_gram520 : Tree 12 := .close 34 0x7362768163a8a685617587a186718571a62176212130321061a58173a653765363522130632032105273607287a15371a271213032108173217387a175a1a37176517031
private theorem box27686_4_gram520_checked : box27686_4_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram518_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram520_run (by decide +kernel)

def box27686_4_gram518 : Tree 12 := .split 3 0x213032108173 1 7 (-27563401360259) box27686_4_gram519 box27686_4_gram520
private theorem box27686_4_gram518_checked : box27686_4_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram514_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram518_run box27686_4_gram518_left_eq box27686_4_gram518_right_eq box27686_4_gram519_checked box27686_4_gram520_checked

def box27686_4_gram514 : Tree 12 := .split 2 0x87a175a1 3 7 (71572960896630) box27686_4_gram515 box27686_4_gram518
private theorem box27686_4_gram514_checked : box27686_4_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram513_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram514_run box27686_4_gram514_left_eq box27686_4_gram514_right_eq box27686_4_gram515_checked box27686_4_gram518_checked

private def box27686_4_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram513_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_4_gram521_run0 : Option (Grid 12) := box27686_4_gram521_run0Rows.map Grid.ofRows
private theorem box27686_4_gram521_run0_eq : (box27686_4_gram513_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_4_gram521_run0 := by decide +kernel

private theorem box27686_4_gram521_run : box27686_4_gram513_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_4_gram521_run0 :=
  box27686_4_gram521_run0_eq

private def box27686_4_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram521_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram521_left : Option (Grid 12) := box27686_4_gram521_leftRows.map Grid.ofRows
private theorem box27686_4_gram521_left_eq : splitChild? row27686Orientation.signs box27686_4_gram521_run0 0 0 3 7 (71572960896630) false = box27686_4_gram521_left := by decide +kernel

private def box27686_4_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram521_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram521_right : Option (Grid 12) := box27686_4_gram521_rightRows.map Grid.ofRows
private theorem box27686_4_gram521_right_eq : splitChild? row27686Orientation.signs box27686_4_gram521_run0 0 0 3 7 (71572960896630) true = box27686_4_gram521_right := by decide +kernel

private def box27686_4_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram521_left.bind (run row27686Orientation.signs 32 0x21866175867382738173618263728732763287a176818671826163a861a58273817387a1a6718671876176216175817387a17621321061a581737653635287a1a6212130321061a5a27352738173a653635287a1213063203210527381736072703287a121303210217376536372a37153717031))).map Grid.toRows)
private def box27686_4_gram522_run0 : Option (Grid 12) := box27686_4_gram522_run0Rows.map Grid.ofRows
private theorem box27686_4_gram522_run0_eq : (box27686_4_gram521_left.bind (run row27686Orientation.signs 32 0x21866175867382738173618263728732763287a176818671826163a861a58273817387a1a6718671876176216175817387a17621321061a581737653635287a1a6212130321061a5a27352738173a653635287a1213063203210527381736072703287a121303210217376536372a37153717031)) = box27686_4_gram522_run0 := by decide +kernel

private def box27686_4_gram522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram522_run0.bind (run row27686Orientation.signs 26 0x21866175867382738173618263728732763287a176818671826163a861a58273817387a1a6718671876176216175817387a17621))).map Grid.toRows)
private def box27686_4_gram522_run32 : Option (Grid 12) := box27686_4_gram522_run32Rows.map Grid.ofRows
private theorem box27686_4_gram522_run32_eq : (box27686_4_gram522_run0.bind (run row27686Orientation.signs 26 0x21866175867382738173618263728732763287a176818671826163a861a58273817387a1a6718671876176216175817387a17621)) = box27686_4_gram522_run32 := by decide +kernel

private theorem box27686_4_gram522_run : box27686_4_gram521_left.bind (run row27686Orientation.signs 58 0x21866175867382738173618263728732763287a176818671826163a861a58273817387a1a6718671876176216175817387a17621321061a581737653635287a1a6212130321061a5a27352738173a653635287a1213063203210527381736072703287a121303210217376536372a37153717031) = box27686_4_gram522_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x21866175867382738173618263728732763287a176818671826163a861a58273817387a1a6718671876176216175817387a17621321061a581737653635287a1a6212130321061a5a27352738173a653635287a1213063203210527381736072703287a121303210217376536372a37153717031 box27686_4_gram522_run0_eq (box27686_4_gram522_run32_eq)

def box27686_4_gram522 : Tree 12 := .close 58 0x21866175867382738173618263728732763287a176818671826163a861a58273817387a1a6718671876176216175817387a17621321061a581737653635287a1a6212130321061a5a27352738173a653635287a1213063203210527381736072703287a121303210217376536372a37153717031
private theorem box27686_4_gram522_checked : box27686_4_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram521_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram522_run (by decide +kernel)

private def box27686_4_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram521_right.bind (run row27686Orientation.signs 5 0x21303210213032102173))).map Grid.toRows)
private def box27686_4_gram523_run0 : Option (Grid 12) := box27686_4_gram523_run0Rows.map Grid.ofRows
private theorem box27686_4_gram523_run0_eq : (box27686_4_gram521_right.bind (run row27686Orientation.signs 5 0x21303210213032102173)) = box27686_4_gram523_run0 := by decide +kernel

private theorem box27686_4_gram523_run : box27686_4_gram521_right.bind (run row27686Orientation.signs 5 0x21303210213032102173) = box27686_4_gram523_run0 :=
  box27686_4_gram523_run0_eq

private def box27686_4_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram523_run0 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram523_left : Option (Grid 12) := box27686_4_gram523_leftRows.map Grid.ofRows
private theorem box27686_4_gram523_left_eq : splitChild? row27686Orientation.signs box27686_4_gram523_run0 0 0 1 7 (-27563401360259) false = box27686_4_gram523_left := by decide +kernel

private def box27686_4_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram523_run0 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram523_right : Option (Grid 12) := box27686_4_gram523_rightRows.map Grid.ofRows
private theorem box27686_4_gram523_right_eq : splitChild? row27686Orientation.signs box27686_4_gram523_run0 0 0 1 7 (-27563401360259) true = box27686_4_gram523_right := by decide +kernel

private def box27686_4_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram523_left.bind (run row27686Orientation.signs 32 0xb265b253b562b532b398b29752b6b265978387a1b7818741b198b597b297b18481939783917387a1b781957187419541973192a084909840b198b197b184a974917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a18471903184909840b3989174819397839173807387a184a198409174819397839173807387a184a19840917481939783527387a184a1403198408493a9838473a273817380739143a07287a154715371437140313270984084a743a78173a073807387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram524_run0 : Option (Grid 12) := box27686_4_gram524_run0Rows.map Grid.ofRows
private theorem box27686_4_gram524_run0_eq : (box27686_4_gram523_left.bind (run row27686Orientation.signs 32 0xb265b253b562b532b398b29752b6b265978387a1b7818741b198b597b297b18481939783917387a1b781957187419541973192a084909840b198b197b184a974917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a18471903184909840b3989174819397839173807387a184a198409174819397839173807387a184a19840917481939783527387a184a1403198408493a9838473a273817380739143a07287a154715371437140313270984084a743a78173a073807387a175a1a471a37143717031)) = box27686_4_gram524_run0 := by decide +kernel

private def box27686_4_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram524_run0.bind (run row27686Orientation.signs 32 0xb265b253b562b532b398b29752b6b265978387a1b7818741b198b597b297b18481939783917387a1b781957187419541973192a084909840b198b197b184a974917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a18471903184909840b3989174819397839173807387a184a198409174819397839173807387a184a1984091748193))).map Grid.toRows)
private def box27686_4_gram524_run32 : Option (Grid 12) := box27686_4_gram524_run32Rows.map Grid.ofRows
private theorem box27686_4_gram524_run32_eq : (box27686_4_gram524_run0.bind (run row27686Orientation.signs 32 0xb265b253b562b532b398b29752b6b265978387a1b7818741b198b597b297b18481939783917387a1b781957187419541973192a084909840b198b197b184a974917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a18471903184909840b3989174819397839173807387a184a198409174819397839173807387a184a1984091748193)) = box27686_4_gram524_run32 := by decide +kernel

private def box27686_4_gram524_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram524_run32.bind (run row27686Orientation.signs 32 0xb265b253b562b532b398b29752b6b265978387a1b7818741b198b597b297b18481939783917387a1b781957187419541973192a084909840b198b197b184a974917481939783b1839173807387a1b78184719731903184909840b398))).map Grid.toRows)
private def box27686_4_gram524_run64 : Option (Grid 12) := box27686_4_gram524_run64Rows.map Grid.ofRows
private theorem box27686_4_gram524_run64_eq : (box27686_4_gram524_run32.bind (run row27686Orientation.signs 32 0xb265b253b562b532b398b29752b6b265978387a1b7818741b198b597b297b18481939783917387a1b781957187419541973192a084909840b198b197b184a974917481939783b1839173807387a1b78184719731903184909840b398)) = box27686_4_gram524_run64 := by decide +kernel

private def box27686_4_gram524_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram524_run64.bind (run row27686Orientation.signs 14 0xb265b253b562b532b398b29752b6b265978387a1b7818741b198b597))).map Grid.toRows)
private def box27686_4_gram524_run96 : Option (Grid 12) := box27686_4_gram524_run96Rows.map Grid.ofRows
private theorem box27686_4_gram524_run96_eq : (box27686_4_gram524_run64.bind (run row27686Orientation.signs 14 0xb265b253b562b532b398b29752b6b265978387a1b7818741b198b597)) = box27686_4_gram524_run96 := by decide +kernel

private theorem box27686_4_gram524_run : box27686_4_gram523_left.bind (run row27686Orientation.signs 110 0xb265b253b562b532b398b29752b6b265978387a1b7818741b198b597b297b18481939783917387a1b781957187419541973192a084909840b198b197b184a974917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a18471903184909840b3989174819397839173807387a184a198409174819397839173807387a184a19840917481939783527387a184a1403198408493a9838473a273817380739143a07287a154715371437140313270984084a743a78173a073807387a175a1a471a37143717031) = box27686_4_gram524_run96 :=
  run_from_eq row27686Orientation.signs 32 78 0xb265b253b562b532b398b29752b6b265978387a1b7818741b198b597b297b18481939783917387a1b781957187419541973192a084909840b198b197b184a974917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a18471903184909840b3989174819397839173807387a184a198409174819397839173807387a184a19840917481939783527387a184a1403198408493a9838473a273817380739143a07287a154715371437140313270984084a743a78173a073807387a175a1a471a37143717031 box27686_4_gram524_run0_eq (run_from_eq row27686Orientation.signs 32 46 0xb265b253b562b532b398b29752b6b265978387a1b7818741b198b597b297b18481939783917387a1b781957187419541973192a084909840b198b197b184a974917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a18471903184909840b3989174819397839173807387a184a198409174819397839173807387a184a1984091748193 box27686_4_gram524_run32_eq (run_from_eq row27686Orientation.signs 32 14 0xb265b253b562b532b398b29752b6b265978387a1b7818741b198b597b297b18481939783917387a1b781957187419541973192a084909840b198b197b184a974917481939783b1839173807387a1b78184719731903184909840b398 box27686_4_gram524_run64_eq (box27686_4_gram524_run96_eq)))

def box27686_4_gram524 : Tree 12 := .close 110 0xb265b253b562b532b398b29752b6b265978387a1b7818741b198b597b297b18481939783917387a1b781957187419541973192a084909840b198b197b184a974917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a18471903184909840b3989174819397839173807387a184a198409174819397839173807387a184a19840917481939783527387a184a1403198408493a9838473a273817380739143a07287a154715371437140313270984084a743a78173a073807387a175a1a471a37143717031
private theorem box27686_4_gram524_checked : box27686_4_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram523_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram524_run (by decide +kernel)

private def box27686_4_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram523_right.bind (run row27686Orientation.signs 32 0x1083807281627062873287a1768160818261862121303210617582738173807387a176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a371537176517031))).map Grid.toRows)
private def box27686_4_gram525_run0 : Option (Grid 12) := box27686_4_gram525_run0Rows.map Grid.ofRows
private theorem box27686_4_gram525_run0_eq : (box27686_4_gram523_right.bind (run row27686Orientation.signs 32 0x1083807281627062873287a1768160818261862121303210617582738173807387a176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a371537176517031)) = box27686_4_gram525_run0 := by decide +kernel

private def box27686_4_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram525_run0.bind (run row27686Orientation.signs 8 0x1083807281627062873287a176816081))).map Grid.toRows)
private def box27686_4_gram525_run32 : Option (Grid 12) := box27686_4_gram525_run32Rows.map Grid.ofRows
private theorem box27686_4_gram525_run32_eq : (box27686_4_gram525_run0.bind (run row27686Orientation.signs 8 0x1083807281627062873287a176816081)) = box27686_4_gram525_run32 := by decide +kernel

private theorem box27686_4_gram525_run : box27686_4_gram523_right.bind (run row27686Orientation.signs 40 0x1083807281627062873287a1768160818261862121303210617582738173807387a176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a371537176517031) = box27686_4_gram525_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x1083807281627062873287a1768160818261862121303210617582738173807387a176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a371537176517031 box27686_4_gram525_run0_eq (box27686_4_gram525_run32_eq)

def box27686_4_gram525 : Tree 12 := .close 40 0x1083807281627062873287a1768160818261862121303210617582738173807387a176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a371537176517031
private theorem box27686_4_gram525_checked : box27686_4_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram523_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram525_run (by decide +kernel)

def box27686_4_gram523 : Tree 12 := .split 5 0x21303210213032102173 1 7 (-27563401360259) box27686_4_gram524 box27686_4_gram525
private theorem box27686_4_gram523_checked : box27686_4_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram521_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram523_run box27686_4_gram523_left_eq box27686_4_gram523_right_eq box27686_4_gram524_checked box27686_4_gram525_checked

def box27686_4_gram521 : Tree 12 := .split 1 0x75a1 3 7 (71572960896630) box27686_4_gram522 box27686_4_gram523
private theorem box27686_4_gram521_checked : box27686_4_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram513_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram521_run box27686_4_gram521_left_eq box27686_4_gram521_right_eq box27686_4_gram522_checked box27686_4_gram523_checked

def box27686_4_gram513 : Tree 12 := .split 11 0x92302130321021732130321021303210a2732173a371 1 10 (86612758542120) box27686_4_gram514 box27686_4_gram521
private theorem box27686_4_gram513_checked : box27686_4_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram507_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram513_run box27686_4_gram513_left_eq box27686_4_gram513_right_eq box27686_4_gram514_checked box27686_4_gram521_checked

def box27686_4_gram507 : Tree 12 := .split 0 0x0 1 7 (-39373272796631) box27686_4_gram508 box27686_4_gram513
theorem box27686_4_gram507_checked : box27686_4_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram506_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram507_run box27686_4_gram507_left_eq box27686_4_gram507_right_eq box27686_4_gram508_checked box27686_4_gram513_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
