module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

/-! # Gram checks for row 18909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram36_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_6_gram37_run0 : Option (Grid 12) := box18909_6_gram37_run0Rows.map Grid.ofRows
private theorem box18909_6_gram37_run0_eq : (box18909_6_gram36_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_6_gram37_run0 := by decide +kernel

private theorem box18909_6_gram37_run : box18909_6_gram36_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_6_gram37_run0 :=
  box18909_6_gram37_run0_eq

private def box18909_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram37_run0 0 0 5 9 (26452327536879) false).map Grid.toRows)
private def box18909_6_gram37_left : Option (Grid 12) := box18909_6_gram37_leftRows.map Grid.ofRows
private theorem box18909_6_gram37_left_eq : splitChild? row18909Orientation.signs box18909_6_gram37_run0 0 0 5 9 (26452327536879) false = box18909_6_gram37_left := by decide +kernel

private def box18909_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram37_run0 0 0 5 9 (26452327536879) true).map Grid.toRows)
private def box18909_6_gram37_right : Option (Grid 12) := box18909_6_gram37_rightRows.map Grid.ofRows
private theorem box18909_6_gram37_right_eq : splitChild? row18909Orientation.signs box18909_6_gram37_run0 0 0 5 9 (26452327536879) true = box18909_6_gram37_right := by decide +kernel

private theorem box18909_6_gram38_run : box18909_6_gram37_left.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram37_left :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram37_left

private def box18909_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram37_left 0 0 1 9 (50914250039888) false).map Grid.toRows)
private def box18909_6_gram38_left : Option (Grid 12) := box18909_6_gram38_leftRows.map Grid.ofRows
private theorem box18909_6_gram38_left_eq : splitChild? row18909Orientation.signs box18909_6_gram37_left 0 0 1 9 (50914250039888) false = box18909_6_gram38_left := by decide +kernel

private def box18909_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram37_left 0 0 1 9 (50914250039888) true).map Grid.toRows)
private def box18909_6_gram38_right : Option (Grid 12) := box18909_6_gram38_rightRows.map Grid.ofRows
private theorem box18909_6_gram38_right_eq : splitChild? row18909Orientation.signs box18909_6_gram37_left 0 0 1 9 (50914250039888) true = box18909_6_gram38_right := by decide +kernel

private def box18909_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram38_left.bind (run row18909Orientation.signs 2 0x61945491))).map Grid.toRows)
private def box18909_6_gram39_run0 : Option (Grid 12) := box18909_6_gram39_run0Rows.map Grid.ofRows
private theorem box18909_6_gram39_run0_eq : (box18909_6_gram38_left.bind (run row18909Orientation.signs 2 0x61945491)) = box18909_6_gram39_run0 := by decide +kernel

private theorem box18909_6_gram39_run : box18909_6_gram38_left.bind (run row18909Orientation.signs 2 0x61945491) = box18909_6_gram39_run0 :=
  box18909_6_gram39_run0_eq

private def box18909_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram39_run0 0 0 3 9 (-78814278871933) false).map Grid.toRows)
private def box18909_6_gram39_left : Option (Grid 12) := box18909_6_gram39_leftRows.map Grid.ofRows
private theorem box18909_6_gram39_left_eq : splitChild? row18909Orientation.signs box18909_6_gram39_run0 0 0 3 9 (-78814278871933) false = box18909_6_gram39_left := by decide +kernel

private def box18909_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram39_run0 0 0 3 9 (-78814278871933) true).map Grid.toRows)
private def box18909_6_gram39_right : Option (Grid 12) := box18909_6_gram39_rightRows.map Grid.ofRows
private theorem box18909_6_gram39_right_eq : splitChild? row18909Orientation.signs box18909_6_gram39_run0 0 0 3 9 (-78814278871933) true = box18909_6_gram39_right := by decide +kernel

private def box18909_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram39_left.bind (run row18909Orientation.signs 9 0x725360528541503163977593719353914391))).map Grid.toRows)
private def box18909_6_gram40_run0 : Option (Grid 12) := box18909_6_gram40_run0Rows.map Grid.ofRows
private theorem box18909_6_gram40_run0_eq : (box18909_6_gram39_left.bind (run row18909Orientation.signs 9 0x725360528541503163977593719353914391)) = box18909_6_gram40_run0 := by decide +kernel

private theorem box18909_6_gram40_run : box18909_6_gram39_left.bind (run row18909Orientation.signs 9 0x725360528541503163977593719353914391) = box18909_6_gram40_run0 :=
  box18909_6_gram40_run0_eq

private def box18909_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram40_run0 0 0 5 9 (10988584976937) false).map Grid.toRows)
private def box18909_6_gram40_left : Option (Grid 12) := box18909_6_gram40_leftRows.map Grid.ofRows
private theorem box18909_6_gram40_left_eq : splitChild? row18909Orientation.signs box18909_6_gram40_run0 0 0 5 9 (10988584976937) false = box18909_6_gram40_left := by decide +kernel

private def box18909_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram40_run0 0 0 5 9 (10988584976937) true).map Grid.toRows)
private def box18909_6_gram40_right : Option (Grid 12) := box18909_6_gram40_rightRows.map Grid.ofRows
private theorem box18909_6_gram40_right_eq : splitChild? row18909Orientation.signs box18909_6_gram40_run0 0 0 5 9 (10988584976937) true = box18909_6_gram40_right := by decide +kernel

private def box18909_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram40_left.bind (run row18909Orientation.signs 32 0x319881b6b1868695b1956195b965986591658594b1846184816461838143b562653285418631432121303210b4965496b2964296219664956395619581949263985364539253653285916571213032102196b9a5926363926372617276912130612032107296819476937293985392532153609263902130321092532153549153919051))).map Grid.toRows)
private def box18909_6_gram41_run0 : Option (Grid 12) := box18909_6_gram41_run0Rows.map Grid.ofRows
private theorem box18909_6_gram41_run0_eq : (box18909_6_gram40_left.bind (run row18909Orientation.signs 32 0x319881b6b1868695b1956195b965986591658594b1846184816461838143b562653285418631432121303210b4965496b2964296219664956395619581949263985364539253653285916571213032102196b9a5926363926372617276912130612032107296819476937293985392532153609263902130321092532153549153919051)) = box18909_6_gram41_run0 := by decide +kernel

private def box18909_6_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram41_run0.bind (run row18909Orientation.signs 32 0x319881b6b1868695b1956195b965986591658594b1846184816461838143b562653285418631432121303210b4965496b296429621966495639561958194926398536453))).map Grid.toRows)
private def box18909_6_gram41_run32 : Option (Grid 12) := box18909_6_gram41_run32Rows.map Grid.ofRows
private theorem box18909_6_gram41_run32_eq : (box18909_6_gram41_run0.bind (run row18909Orientation.signs 32 0x319881b6b1868695b1956195b965986591658594b1846184816461838143b562653285418631432121303210b4965496b296429621966495639561958194926398536453)) = box18909_6_gram41_run32 := by decide +kernel

private def box18909_6_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram41_run32.bind (run row18909Orientation.signs 2 0x319881b6))).map Grid.toRows)
private def box18909_6_gram41_run64 : Option (Grid 12) := box18909_6_gram41_run64Rows.map Grid.ofRows
private theorem box18909_6_gram41_run64_eq : (box18909_6_gram41_run32.bind (run row18909Orientation.signs 2 0x319881b6)) = box18909_6_gram41_run64 := by decide +kernel

private theorem box18909_6_gram41_run : box18909_6_gram40_left.bind (run row18909Orientation.signs 66 0x319881b6b1868695b1956195b965986591658594b1846184816461838143b562653285418631432121303210b4965496b2964296219664956395619581949263985364539253653285916571213032102196b9a5926363926372617276912130612032107296819476937293985392532153609263902130321092532153549153919051) = box18909_6_gram41_run64 :=
  run_from_eq row18909Orientation.signs 32 34 0x319881b6b1868695b1956195b965986591658594b1846184816461838143b562653285418631432121303210b4965496b2964296219664956395619581949263985364539253653285916571213032102196b9a5926363926372617276912130612032107296819476937293985392532153609263902130321092532153549153919051 box18909_6_gram41_run0_eq (run_from_eq row18909Orientation.signs 32 2 0x319881b6b1868695b1956195b965986591658594b1846184816461838143b562653285418631432121303210b4965496b296429621966495639561958194926398536453 box18909_6_gram41_run32_eq (box18909_6_gram41_run64_eq))

def box18909_6_gram41 : Tree 12 := .close 66 0x319881b6b1868695b1956195b965986591658594b1846184816461838143b562653285418631432121303210b4965496b2964296219664956395619581949263985364539253653285916571213032102196b9a5926363926372617276912130612032107296819476937293985392532153609263902130321092532153549153919051
private theorem box18909_6_gram41_checked : box18909_6_gram41.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram41_run (by decide +kernel)

private def box18909_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram40_right.bind (run row18909Orientation.signs 14 0xa195a971a195a971a1957693a97163907296a1757293925390516120))).map Grid.toRows)
private def box18909_6_gram42_run0 : Option (Grid 12) := box18909_6_gram42_run0Rows.map Grid.ofRows
private theorem box18909_6_gram42_run0_eq : (box18909_6_gram40_right.bind (run row18909Orientation.signs 14 0xa195a971a195a971a1957693a97163907296a1757293925390516120)) = box18909_6_gram42_run0 := by decide +kernel

private theorem box18909_6_gram42_run : box18909_6_gram40_right.bind (run row18909Orientation.signs 14 0xa195a971a195a971a1957693a97163907296a1757293925390516120) = box18909_6_gram42_run0 :=
  box18909_6_gram42_run0_eq

private def box18909_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram42_run0 0 0 1 9 (35489179062933) false).map Grid.toRows)
private def box18909_6_gram42_left : Option (Grid 12) := box18909_6_gram42_leftRows.map Grid.ofRows
private theorem box18909_6_gram42_left_eq : splitChild? row18909Orientation.signs box18909_6_gram42_run0 0 0 1 9 (35489179062933) false = box18909_6_gram42_left := by decide +kernel

private def box18909_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram42_run0 0 0 1 9 (35489179062933) true).map Grid.toRows)
private def box18909_6_gram42_right : Option (Grid 12) := box18909_6_gram42_rightRows.map Grid.ofRows
private theorem box18909_6_gram42_right_eq : splitChild? row18909Orientation.signs box18909_6_gram42_run0 0 0 1 9 (35489179062933) true = box18909_6_gram42_right := by decide +kernel

private def box18909_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram42_left.bind (run row18909Orientation.signs 32 0xa198a8b6a6958695a19598659853865363526532a69165916391a9718541984032102196a195859461947193985392538143637261727691549153914391a9719051))).map Grid.toRows)
private def box18909_6_gram43_run0 : Option (Grid 12) := box18909_6_gram43_run0Rows.map Grid.ofRows
private theorem box18909_6_gram43_run0_eq : (box18909_6_gram42_left.bind (run row18909Orientation.signs 32 0xa198a8b6a6958695a19598659853865363526532a69165916391a9718541984032102196a195859461947193985392538143637261727691549153914391a9719051)) = box18909_6_gram43_run0 := by decide +kernel

private def box18909_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram43_run0.bind (run row18909Orientation.signs 1 0xa198))).map Grid.toRows)
private def box18909_6_gram43_run32 : Option (Grid 12) := box18909_6_gram43_run32Rows.map Grid.ofRows
private theorem box18909_6_gram43_run32_eq : (box18909_6_gram43_run0.bind (run row18909Orientation.signs 1 0xa198)) = box18909_6_gram43_run32 := by decide +kernel

private theorem box18909_6_gram43_run : box18909_6_gram42_left.bind (run row18909Orientation.signs 33 0xa198a8b6a6958695a19598659853865363526532a69165916391a9718541984032102196a195859461947193985392538143637261727691549153914391a9719051) = box18909_6_gram43_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0xa198a8b6a6958695a19598659853865363526532a69165916391a9718541984032102196a195859461947193985392538143637261727691549153914391a9719051 box18909_6_gram43_run0_eq (box18909_6_gram43_run32_eq)

def box18909_6_gram43 : Tree 12 := .close 33 0xa198a8b6a6958695a19598659853865363526532a69165916391a9718541984032102196a195859461947193985392538143637261727691549153914391a9719051
private theorem box18909_6_gram43_checked : box18909_6_gram43.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram43_run (by decide +kernel)

private def box18909_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram42_right.bind (run row18909Orientation.signs 17 0x31202196619464939253639261727691439143512130321071939253215354915391))).map Grid.toRows)
private def box18909_6_gram44_run0 : Option (Grid 12) := box18909_6_gram44_run0Rows.map Grid.ofRows
private theorem box18909_6_gram44_run0_eq : (box18909_6_gram42_right.bind (run row18909Orientation.signs 17 0x31202196619464939253639261727691439143512130321071939253215354915391)) = box18909_6_gram44_run0 := by decide +kernel

private theorem box18909_6_gram44_run : box18909_6_gram42_right.bind (run row18909Orientation.signs 17 0x31202196619464939253639261727691439143512130321071939253215354915391) = box18909_6_gram44_run0 :=
  box18909_6_gram44_run0_eq

def box18909_6_gram44 : Tree 12 := .close 17 0x31202196619464939253639261727691439143512130321071939253215354915391
private theorem box18909_6_gram44_checked : box18909_6_gram44.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram44_run (by decide +kernel)

def box18909_6_gram42 : Tree 12 := .split 14 0xa195a971a195a971a1957693a97163907296a1757293925390516120 1 9 (35489179062933) box18909_6_gram43 box18909_6_gram44
private theorem box18909_6_gram42_checked : box18909_6_gram42.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram40_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram42_run box18909_6_gram42_left_eq box18909_6_gram42_right_eq box18909_6_gram43_checked box18909_6_gram44_checked

def box18909_6_gram40 : Tree 12 := .split 9 0x725360528541503163977593719353914391 5 9 (10988584976937) box18909_6_gram41 box18909_6_gram42
private theorem box18909_6_gram40_checked : box18909_6_gram40.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram40_run box18909_6_gram40_left_eq box18909_6_gram40_right_eq box18909_6_gram41_checked box18909_6_gram42_checked

private def box18909_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram39_right.bind (run row18909Orientation.signs 6 0x321092532130321021535391))).map Grid.toRows)
private def box18909_6_gram45_run0 : Option (Grid 12) := box18909_6_gram45_run0Rows.map Grid.ofRows
private theorem box18909_6_gram45_run0_eq : (box18909_6_gram39_right.bind (run row18909Orientation.signs 6 0x321092532130321021535391)) = box18909_6_gram45_run0 := by decide +kernel

private theorem box18909_6_gram45_run : box18909_6_gram39_right.bind (run row18909Orientation.signs 6 0x321092532130321021535391) = box18909_6_gram45_run0 :=
  box18909_6_gram45_run0_eq

private def box18909_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram45_run0 0 0 5 9 (10988584976937) false).map Grid.toRows)
private def box18909_6_gram45_left : Option (Grid 12) := box18909_6_gram45_leftRows.map Grid.ofRows
private theorem box18909_6_gram45_left_eq : splitChild? row18909Orientation.signs box18909_6_gram45_run0 0 0 5 9 (10988584976937) false = box18909_6_gram45_left := by decide +kernel

private def box18909_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram45_run0 0 0 5 9 (10988584976937) true).map Grid.toRows)
private def box18909_6_gram45_right : Option (Grid 12) := box18909_6_gram45_rightRows.map Grid.ofRows
private theorem box18909_6_gram45_right_eq : splitChild? row18909Orientation.signs box18909_6_gram45_run0 0 0 5 9 (10988584976937) true = box18909_6_gram45_right := by decide +kernel

private def box18909_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram45_left.bind (run row18909Orientation.signs 32 0x8164819361838143613243218640213063203210219698656184608498644051854186316495639561958694814365326032432150212130321054964296219664954395619565322130321021966195649365322130321021966395619565322130321021966172769165917293925372536172769132106193765372532153639263902130321072962153609221303210759392532153549153919051))).map Grid.toRows)
private def box18909_6_gram46_run0 : Option (Grid 12) := box18909_6_gram46_run0Rows.map Grid.ofRows
private theorem box18909_6_gram46_run0_eq : (box18909_6_gram45_left.bind (run row18909Orientation.signs 32 0x8164819361838143613243218640213063203210219698656184608498644051854186316495639561958694814365326032432150212130321054964296219664954395619565322130321021966195649365322130321021966395619565322130321021966172769165917293925372536172769132106193765372532153639263902130321072962153609221303210759392532153549153919051)) = box18909_6_gram46_run0 := by decide +kernel

private def box18909_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram46_run0.bind (run row18909Orientation.signs 32 0x81648193618381436132432186402130632032102196986561846084986440518541863164956395619586948143653260324321502121303210549642962196649543956195653221303210219661956493653221303210219663956195))).map Grid.toRows)
private def box18909_6_gram46_run32 : Option (Grid 12) := box18909_6_gram46_run32Rows.map Grid.ofRows
private theorem box18909_6_gram46_run32_eq : (box18909_6_gram46_run0.bind (run row18909Orientation.signs 32 0x81648193618381436132432186402130632032102196986561846084986440518541863164956395619586948143653260324321502121303210549642962196649543956195653221303210219661956493653221303210219663956195)) = box18909_6_gram46_run32 := by decide +kernel

private def box18909_6_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram46_run32.bind (run row18909Orientation.signs 15 0x816481936183814361324321864021306320321021969865618460849864))).map Grid.toRows)
private def box18909_6_gram46_run64 : Option (Grid 12) := box18909_6_gram46_run64Rows.map Grid.ofRows
private theorem box18909_6_gram46_run64_eq : (box18909_6_gram46_run32.bind (run row18909Orientation.signs 15 0x816481936183814361324321864021306320321021969865618460849864)) = box18909_6_gram46_run64 := by decide +kernel

private theorem box18909_6_gram46_run : box18909_6_gram45_left.bind (run row18909Orientation.signs 79 0x8164819361838143613243218640213063203210219698656184608498644051854186316495639561958694814365326032432150212130321054964296219664954395619565322130321021966195649365322130321021966395619565322130321021966172769165917293925372536172769132106193765372532153639263902130321072962153609221303210759392532153549153919051) = box18909_6_gram46_run64 :=
  run_from_eq row18909Orientation.signs 32 47 0x8164819361838143613243218640213063203210219698656184608498644051854186316495639561958694814365326032432150212130321054964296219664954395619565322130321021966195649365322130321021966395619565322130321021966172769165917293925372536172769132106193765372532153639263902130321072962153609221303210759392532153549153919051 box18909_6_gram46_run0_eq (run_from_eq row18909Orientation.signs 32 15 0x81648193618381436132432186402130632032102196986561846084986440518541863164956395619586948143653260324321502121303210549642962196649543956195653221303210219661956493653221303210219663956195 box18909_6_gram46_run32_eq (box18909_6_gram46_run64_eq))

def box18909_6_gram46 : Tree 12 := .close 79 0x8164819361838143613243218640213063203210219698656184608498644051854186316495639561958694814365326032432150212130321054964296219664954395619565322130321021966195649365322130321021966395619565322130321021966172769165917293925372536172769132106193765372532153639263902130321072962153609221303210759392532153549153919051
private theorem box18909_6_gram46_checked : box18909_6_gram46.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram46_run (by decide +kernel)

private def box18909_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram45_right.bind (run row18909Orientation.signs 32 0x91838163986298328132613282312130321063b8b39682962196b986639598656184986492536172653276918541983186312130321054962196649563958694729392538143617265324321213032107296429621966495439572939253617265327691213032105496729621966493729392536172653276912130321072962196639572939253617265327691213032107296219672939253617276916591213032107293925321536172769121303210729676937293619392537253215363926390213032104395759392532153609253919051))).map Grid.toRows)
private def box18909_6_gram47_run0 : Option (Grid 12) := box18909_6_gram47_run0Rows.map Grid.ofRows
private theorem box18909_6_gram47_run0_eq : (box18909_6_gram45_right.bind (run row18909Orientation.signs 32 0x91838163986298328132613282312130321063b8b39682962196b986639598656184986492536172653276918541983186312130321054962196649563958694729392538143617265324321213032107296429621966495439572939253617265327691213032105496729621966493729392536172653276912130321072962196639572939253617265327691213032107296219672939253617276916591213032107293925321536172769121303210729676937293619392537253215363926390213032104395759392532153609253919051)) = box18909_6_gram47_run0 := by decide +kernel

private def box18909_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram47_run0.bind (run row18909Orientation.signs 32 0x91838163986298328132613282312130321063b8b39682962196b9866395986561849864925361726532769185419831863121303210549621966495639586947293925381436172653243212130321072964296219664954395729392536172653276912130321054967296219664937293925361726532769121303210729621966395729392536172653276912130321072962196))).map Grid.toRows)
private def box18909_6_gram47_run32 : Option (Grid 12) := box18909_6_gram47_run32Rows.map Grid.ofRows
private theorem box18909_6_gram47_run32_eq : (box18909_6_gram47_run0.bind (run row18909Orientation.signs 32 0x91838163986298328132613282312130321063b8b39682962196b9866395986561849864925361726532769185419831863121303210549621966495639586947293925381436172653243212130321072964296219664954395729392536172653276912130321054967296219664937293925361726532769121303210729621966395729392536172653276912130321072962196)) = box18909_6_gram47_run32 := by decide +kernel

private def box18909_6_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram47_run32.bind (run row18909Orientation.signs 32 0x91838163986298328132613282312130321063b8b39682962196b98663959865618498649253617265327691854198318631213032105496219664956395869472939253814361726532432121303210729642962196))).map Grid.toRows)
private def box18909_6_gram47_run64 : Option (Grid 12) := box18909_6_gram47_run64Rows.map Grid.ofRows
private theorem box18909_6_gram47_run64_eq : (box18909_6_gram47_run32.bind (run row18909Orientation.signs 32 0x91838163986298328132613282312130321063b8b39682962196b98663959865618498649253617265327691854198318631213032105496219664956395869472939253814361726532432121303210729642962196)) = box18909_6_gram47_run64 := by decide +kernel

private def box18909_6_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram47_run64.bind (run row18909Orientation.signs 11 0x91838163986298328132613282312130321063b8b396))).map Grid.toRows)
private def box18909_6_gram47_run96 : Option (Grid 12) := box18909_6_gram47_run96Rows.map Grid.ofRows
private theorem box18909_6_gram47_run96_eq : (box18909_6_gram47_run64.bind (run row18909Orientation.signs 11 0x91838163986298328132613282312130321063b8b396)) = box18909_6_gram47_run96 := by decide +kernel

private theorem box18909_6_gram47_run : box18909_6_gram45_right.bind (run row18909Orientation.signs 107 0x91838163986298328132613282312130321063b8b39682962196b986639598656184986492536172653276918541983186312130321054962196649563958694729392538143617265324321213032107296429621966495439572939253617265327691213032105496729621966493729392536172653276912130321072962196639572939253617265327691213032107296219672939253617276916591213032107293925321536172769121303210729676937293619392537253215363926390213032104395759392532153609253919051) = box18909_6_gram47_run96 :=
  run_from_eq row18909Orientation.signs 32 75 0x91838163986298328132613282312130321063b8b39682962196b986639598656184986492536172653276918541983186312130321054962196649563958694729392538143617265324321213032107296429621966495439572939253617265327691213032105496729621966493729392536172653276912130321072962196639572939253617265327691213032107296219672939253617276916591213032107293925321536172769121303210729676937293619392537253215363926390213032104395759392532153609253919051 box18909_6_gram47_run0_eq (run_from_eq row18909Orientation.signs 32 43 0x91838163986298328132613282312130321063b8b39682962196b9866395986561849864925361726532769185419831863121303210549621966495639586947293925381436172653243212130321072964296219664954395729392536172653276912130321054967296219664937293925361726532769121303210729621966395729392536172653276912130321072962196 box18909_6_gram47_run32_eq (run_from_eq row18909Orientation.signs 32 11 0x91838163986298328132613282312130321063b8b39682962196b98663959865618498649253617265327691854198318631213032105496219664956395869472939253814361726532432121303210729642962196 box18909_6_gram47_run64_eq (box18909_6_gram47_run96_eq)))

def box18909_6_gram47 : Tree 12 := .close 107 0x91838163986298328132613282312130321063b8b39682962196b986639598656184986492536172653276918541983186312130321054962196649563958694729392538143617265324321213032107296429621966495439572939253617265327691213032105496729621966493729392536172653276912130321072962196639572939253617265327691213032107296219672939253617276916591213032107293925321536172769121303210729676937293619392537253215363926390213032104395759392532153609253919051
private theorem box18909_6_gram47_checked : box18909_6_gram47.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram47_run (by decide +kernel)

def box18909_6_gram45 : Tree 12 := .split 6 0x321092532130321021535391 5 9 (10988584976937) box18909_6_gram46 box18909_6_gram47
private theorem box18909_6_gram45_checked : box18909_6_gram45.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram45_run box18909_6_gram45_left_eq box18909_6_gram45_right_eq box18909_6_gram46_checked box18909_6_gram47_checked

def box18909_6_gram39 : Tree 12 := .split 2 0x61945491 3 9 (-78814278871933) box18909_6_gram40 box18909_6_gram45
private theorem box18909_6_gram39_checked : box18909_6_gram39.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram39_run box18909_6_gram39_left_eq box18909_6_gram39_right_eq box18909_6_gram40_checked box18909_6_gram45_checked

private def box18909_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram38_right.bind (run row18909Orientation.signs 4 0x9253503154915391))).map Grid.toRows)
private def box18909_6_gram48_run0 : Option (Grid 12) := box18909_6_gram48_run0Rows.map Grid.ofRows
private theorem box18909_6_gram48_run0_eq : (box18909_6_gram38_right.bind (run row18909Orientation.signs 4 0x9253503154915391)) = box18909_6_gram48_run0 := by decide +kernel

private theorem box18909_6_gram48_run : box18909_6_gram38_right.bind (run row18909Orientation.signs 4 0x9253503154915391) = box18909_6_gram48_run0 :=
  box18909_6_gram48_run0_eq

private def box18909_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram48_run0 0 0 3 9 (-78814278871933) false).map Grid.toRows)
private def box18909_6_gram48_left : Option (Grid 12) := box18909_6_gram48_leftRows.map Grid.ofRows
private theorem box18909_6_gram48_left_eq : splitChild? row18909Orientation.signs box18909_6_gram48_run0 0 0 3 9 (-78814278871933) false = box18909_6_gram48_left := by decide +kernel

private def box18909_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram48_run0 0 0 3 9 (-78814278871933) true).map Grid.toRows)
private def box18909_6_gram48_right : Option (Grid 12) := box18909_6_gram48_rightRows.map Grid.ofRows
private theorem box18909_6_gram48_right_eq : splitChild? row18909Orientation.signs box18909_6_gram48_run0 0 0 3 9 (-78814278871933) true = box18909_6_gram48_right := by decide +kernel

private def box18909_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram48_left.bind (run row18909Orientation.signs 16 0x6532639165946194649363924351543163903210439592532153609253919031))).map Grid.toRows)
private def box18909_6_gram49_run0 : Option (Grid 12) := box18909_6_gram49_run0Rows.map Grid.ofRows
private theorem box18909_6_gram49_run0_eq : (box18909_6_gram48_left.bind (run row18909Orientation.signs 16 0x6532639165946194649363924351543163903210439592532153609253919031)) = box18909_6_gram49_run0 := by decide +kernel

private theorem box18909_6_gram49_run : box18909_6_gram48_left.bind (run row18909Orientation.signs 16 0x6532639165946194649363924351543163903210439592532153609253919031) = box18909_6_gram49_run0 :=
  box18909_6_gram49_run0_eq

def box18909_6_gram49 : Tree 12 := .close 16 0x6532639165946194649363924351543163903210439592532153609253919031
private theorem box18909_6_gram49_checked : box18909_6_gram49.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram48_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram49_run (by decide +kernel)

private def box18909_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram48_right.bind (run row18909Orientation.signs 19 0x1063635261526052653265916391619465936493619363926390321043959253215360929031))).map Grid.toRows)
private def box18909_6_gram50_run0 : Option (Grid 12) := box18909_6_gram50_run0Rows.map Grid.ofRows
private theorem box18909_6_gram50_run0_eq : (box18909_6_gram48_right.bind (run row18909Orientation.signs 19 0x1063635261526052653265916391619465936493619363926390321043959253215360929031)) = box18909_6_gram50_run0 := by decide +kernel

private theorem box18909_6_gram50_run : box18909_6_gram48_right.bind (run row18909Orientation.signs 19 0x1063635261526052653265916391619465936493619363926390321043959253215360929031) = box18909_6_gram50_run0 :=
  box18909_6_gram50_run0_eq

def box18909_6_gram50 : Tree 12 := .close 19 0x1063635261526052653265916391619465936493619363926390321043959253215360929031
private theorem box18909_6_gram50_checked : box18909_6_gram50.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram48_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram50_run (by decide +kernel)

def box18909_6_gram48 : Tree 12 := .split 4 0x9253503154915391 3 9 (-78814278871933) box18909_6_gram49 box18909_6_gram50
private theorem box18909_6_gram48_checked : box18909_6_gram48.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram48_run box18909_6_gram48_left_eq box18909_6_gram48_right_eq box18909_6_gram49_checked box18909_6_gram50_checked

def box18909_6_gram38 : Tree 12 := .split 0 0x0 1 9 (50914250039888) box18909_6_gram39 box18909_6_gram48
private theorem box18909_6_gram38_checked : box18909_6_gram38.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram38_run box18909_6_gram38_left_eq box18909_6_gram38_right_eq box18909_6_gram39_checked box18909_6_gram48_checked

private theorem box18909_6_gram51_run : box18909_6_gram37_right.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram37_right :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram37_right

private def box18909_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram37_right 0 0 1 9 (50914250039888) false).map Grid.toRows)
private def box18909_6_gram51_left : Option (Grid 12) := box18909_6_gram51_leftRows.map Grid.ofRows
private theorem box18909_6_gram51_left_eq : splitChild? row18909Orientation.signs box18909_6_gram37_right 0 0 1 9 (50914250039888) false = box18909_6_gram51_left := by decide +kernel

private def box18909_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram37_right 0 0 1 9 (50914250039888) true).map Grid.toRows)
private def box18909_6_gram51_right : Option (Grid 12) := box18909_6_gram51_rightRows.map Grid.ofRows
private theorem box18909_6_gram51_right_eq : splitChild? row18909Orientation.signs box18909_6_gram37_right 0 0 1 9 (50914250039888) true = box18909_6_gram51_right := by decide +kernel

private def box18909_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram51_left.bind (run row18909Orientation.signs 4 0x6194749143919051))).map Grid.toRows)
private def box18909_6_gram52_run0 : Option (Grid 12) := box18909_6_gram52_run0Rows.map Grid.ofRows
private theorem box18909_6_gram52_run0_eq : (box18909_6_gram51_left.bind (run row18909Orientation.signs 4 0x6194749143919051)) = box18909_6_gram52_run0 := by decide +kernel

private theorem box18909_6_gram52_run : box18909_6_gram51_left.bind (run row18909Orientation.signs 4 0x6194749143919051) = box18909_6_gram52_run0 :=
  box18909_6_gram52_run0_eq

private def box18909_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram52_run0 0 0 3 9 (-78814278871933) false).map Grid.toRows)
private def box18909_6_gram52_left : Option (Grid 12) := box18909_6_gram52_leftRows.map Grid.ofRows
private theorem box18909_6_gram52_left_eq : splitChild? row18909Orientation.signs box18909_6_gram52_run0 0 0 3 9 (-78814278871933) false = box18909_6_gram52_left := by decide +kernel

private def box18909_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram52_run0 0 0 3 9 (-78814278871933) true).map Grid.toRows)
private def box18909_6_gram52_right : Option (Grid 12) := box18909_6_gram52_rightRows.map Grid.ofRows
private theorem box18909_6_gram52_right_eq : splitChild? row18909Orientation.signs box18909_6_gram52_run0 0 0 3 9 (-78814278871933) true = box18909_6_gram52_right := by decide +kernel

private def box18909_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram52_left.bind (run row18909Orientation.signs 6 0xa17565936390639775939031))).map Grid.toRows)
private def box18909_6_gram53_run0 : Option (Grid 12) := box18909_6_gram53_run0Rows.map Grid.ofRows
private theorem box18909_6_gram53_run0_eq : (box18909_6_gram52_left.bind (run row18909Orientation.signs 6 0xa17565936390639775939031)) = box18909_6_gram53_run0 := by decide +kernel

private theorem box18909_6_gram53_run : box18909_6_gram52_left.bind (run row18909Orientation.signs 6 0xa17565936390639775939031) = box18909_6_gram53_run0 :=
  box18909_6_gram53_run0_eq

private def box18909_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram53_run0 0 0 5 9 (41916070096820) false).map Grid.toRows)
private def box18909_6_gram53_left : Option (Grid 12) := box18909_6_gram53_leftRows.map Grid.ofRows
private theorem box18909_6_gram53_left_eq : splitChild? row18909Orientation.signs box18909_6_gram53_run0 0 0 5 9 (41916070096820) false = box18909_6_gram53_left := by decide +kernel

private def box18909_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram53_run0 0 0 5 9 (41916070096820) true).map Grid.toRows)
private def box18909_6_gram53_right : Option (Grid 12) := box18909_6_gram53_rightRows.map Grid.ofRows
private theorem box18909_6_gram53_right_eq : splitChild? row18909Orientation.signs box18909_6_gram53_run0 0 0 5 9 (41916070096820) true = box18909_6_gram53_right := by decide +kernel

private def box18909_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram53_left.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195a971a195a971))).map Grid.toRows)
private def box18909_6_gram54_run0 : Option (Grid 12) := box18909_6_gram54_run0Rows.map Grid.ofRows
private theorem box18909_6_gram54_run0_eq : (box18909_6_gram53_left.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195a971a195a971)) = box18909_6_gram54_run0 := by decide +kernel

private theorem box18909_6_gram54_run : box18909_6_gram53_left.bind (run row18909Orientation.signs 8 0xa195a971a195a971a195a971a195a971) = box18909_6_gram54_run0 :=
  box18909_6_gram54_run0_eq

private def box18909_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram54_run0 0 0 1 9 (35489179062933) false).map Grid.toRows)
private def box18909_6_gram54_left : Option (Grid 12) := box18909_6_gram54_leftRows.map Grid.ofRows
private theorem box18909_6_gram54_left_eq : splitChild? row18909Orientation.signs box18909_6_gram54_run0 0 0 1 9 (35489179062933) false = box18909_6_gram54_left := by decide +kernel

private def box18909_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram54_run0 0 0 1 9 (35489179062933) true).map Grid.toRows)
private def box18909_6_gram54_right : Option (Grid 12) := box18909_6_gram54_rightRows.map Grid.ofRows
private theorem box18909_6_gram54_right_eq : splitChild? row18909Orientation.signs box18909_6_gram54_run0 0 0 1 9 (35489179062933) true = box18909_6_gram54_right := by decide +kernel

private def box18909_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram54_left.bind (run row18909Orientation.signs 30 0xa198a8b68695a19598658594985386536532a691a97185419840321021966395a1956195619471939253814361526532549153914391a97192519031))).map Grid.toRows)
private def box18909_6_gram55_run0 : Option (Grid 12) := box18909_6_gram55_run0Rows.map Grid.ofRows
private theorem box18909_6_gram55_run0_eq : (box18909_6_gram54_left.bind (run row18909Orientation.signs 30 0xa198a8b68695a19598658594985386536532a691a97185419840321021966395a1956195619471939253814361526532549153914391a97192519031)) = box18909_6_gram55_run0 := by decide +kernel

private theorem box18909_6_gram55_run : box18909_6_gram54_left.bind (run row18909Orientation.signs 30 0xa198a8b68695a19598658594985386536532a691a97185419840321021966395a1956195619471939253814361526532549153914391a97192519031) = box18909_6_gram55_run0 :=
  box18909_6_gram55_run0_eq

def box18909_6_gram55 : Tree 12 := .close 30 0xa198a8b68695a19598658594985386536532a691a97185419840321021966395a1956195619471939253814361526532549153914391a97192519031
private theorem box18909_6_gram55_checked : box18909_6_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram55_run (by decide +kernel)

private def box18909_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram54_right.bind (run row18909Orientation.signs 11 0x21966195619464539253615265324391659354915391))).map Grid.toRows)
private def box18909_6_gram56_run0 : Option (Grid 12) := box18909_6_gram56_run0Rows.map Grid.ofRows
private theorem box18909_6_gram56_run0_eq : (box18909_6_gram54_right.bind (run row18909Orientation.signs 11 0x21966195619464539253615265324391659354915391)) = box18909_6_gram56_run0 := by decide +kernel

private theorem box18909_6_gram56_run : box18909_6_gram54_right.bind (run row18909Orientation.signs 11 0x21966195619464539253615265324391659354915391) = box18909_6_gram56_run0 :=
  box18909_6_gram56_run0_eq

def box18909_6_gram56 : Tree 12 := .close 11 0x21966195619464539253615265324391659354915391
private theorem box18909_6_gram56_checked : box18909_6_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram56_run (by decide +kernel)

def box18909_6_gram54 : Tree 12 := .split 8 0xa195a971a195a971a195a971a195a971 1 9 (35489179062933) box18909_6_gram55 box18909_6_gram56
private theorem box18909_6_gram54_checked : box18909_6_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram53_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram54_run box18909_6_gram54_left_eq box18909_6_gram54_right_eq box18909_6_gram55_checked box18909_6_gram56_checked

private def box18909_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram53_right.bind (run row18909Orientation.signs 19 0x7296a1952196619592536532a97132106395a195a97121303210a1952153615265325391a971))).map Grid.toRows)
private def box18909_6_gram57_run0 : Option (Grid 12) := box18909_6_gram57_run0Rows.map Grid.ofRows
private theorem box18909_6_gram57_run0_eq : (box18909_6_gram53_right.bind (run row18909Orientation.signs 19 0x7296a1952196619592536532a97132106395a195a97121303210a1952153615265325391a971)) = box18909_6_gram57_run0 := by decide +kernel

private theorem box18909_6_gram57_run : box18909_6_gram53_right.bind (run row18909Orientation.signs 19 0x7296a1952196619592536532a97132106395a195a97121303210a1952153615265325391a971) = box18909_6_gram57_run0 :=
  box18909_6_gram57_run0_eq

private def box18909_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram57_run0 0 0 1 9 (35489179062933) false).map Grid.toRows)
private def box18909_6_gram57_left : Option (Grid 12) := box18909_6_gram57_leftRows.map Grid.ofRows
private theorem box18909_6_gram57_left_eq : splitChild? row18909Orientation.signs box18909_6_gram57_run0 0 0 1 9 (35489179062933) false = box18909_6_gram57_left := by decide +kernel

private def box18909_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram57_run0 0 0 1 9 (35489179062933) true).map Grid.toRows)
private def box18909_6_gram57_right : Option (Grid 12) := box18909_6_gram57_rightRows.map Grid.ofRows
private theorem box18909_6_gram57_right_eq : splitChild? row18909Orientation.signs box18909_6_gram57_run0 0 0 1 9 (35489179062933) true = box18909_6_gram57_right := by decide +kernel

private def box18909_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram57_left.bind (run row18909Orientation.signs 32 0x91a8a8b6a895a195986598538653854365325432a691a9718541432121303210429664956395a1956194719392532153814361726532769164915491539143917291a971925121303210))).map Grid.toRows)
private def box18909_6_gram58_run0 : Option (Grid 12) := box18909_6_gram58_run0Rows.map Grid.ofRows
private theorem box18909_6_gram58_run0_eq : (box18909_6_gram57_left.bind (run row18909Orientation.signs 32 0x91a8a8b6a895a195986598538653854365325432a691a9718541432121303210429664956395a1956194719392532153814361726532769164915491539143917291a971925121303210)) = box18909_6_gram58_run0 := by decide +kernel

private def box18909_6_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram58_run0.bind (run row18909Orientation.signs 5 0x91a8a8b6a895a1959865))).map Grid.toRows)
private def box18909_6_gram58_run32 : Option (Grid 12) := box18909_6_gram58_run32Rows.map Grid.ofRows
private theorem box18909_6_gram58_run32_eq : (box18909_6_gram58_run0.bind (run row18909Orientation.signs 5 0x91a8a8b6a895a1959865)) = box18909_6_gram58_run32 := by decide +kernel

private theorem box18909_6_gram58_run : box18909_6_gram57_left.bind (run row18909Orientation.signs 37 0x91a8a8b6a895a195986598538653854365325432a691a9718541432121303210429664956395a1956194719392532153814361726532769164915491539143917291a971925121303210) = box18909_6_gram58_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x91a8a8b6a895a195986598538653854365325432a691a9718541432121303210429664956395a1956194719392532153814361726532769164915491539143917291a971925121303210 box18909_6_gram58_run0_eq (box18909_6_gram58_run32_eq)

def box18909_6_gram58 : Tree 12 := .close 37 0x91a8a8b6a895a195986598538653854365325432a691a9718541432121303210429664956395a1956194719392532153814361726532769164915491539143917291a971925121303210
private theorem box18909_6_gram58_checked : box18909_6_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram57_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram58_run (by decide +kernel)

private def box18909_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram57_right.bind (run row18909Orientation.signs 4 0x2196619464535491))).map Grid.toRows)
private def box18909_6_gram59_run0 : Option (Grid 12) := box18909_6_gram59_run0Rows.map Grid.ofRows
private theorem box18909_6_gram59_run0_eq : (box18909_6_gram57_right.bind (run row18909Orientation.signs 4 0x2196619464535491)) = box18909_6_gram59_run0 := by decide +kernel

private theorem box18909_6_gram59_run : box18909_6_gram57_right.bind (run row18909Orientation.signs 4 0x2196619464535491) = box18909_6_gram59_run0 :=
  box18909_6_gram59_run0_eq

def box18909_6_gram59 : Tree 12 := .close 4 0x2196619464535491
private theorem box18909_6_gram59_checked : box18909_6_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram57_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram59_run (by decide +kernel)

def box18909_6_gram57 : Tree 12 := .split 19 0x7296a1952196619592536532a97132106395a195a97121303210a1952153615265325391a971 1 9 (35489179062933) box18909_6_gram58 box18909_6_gram59
private theorem box18909_6_gram57_checked : box18909_6_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram53_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram57_run box18909_6_gram57_left_eq box18909_6_gram57_right_eq box18909_6_gram58_checked box18909_6_gram59_checked

def box18909_6_gram53 : Tree 12 := .split 6 0xa17565936390639775939031 5 9 (41916070096820) box18909_6_gram54 box18909_6_gram57
private theorem box18909_6_gram53_checked : box18909_6_gram53.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram52_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram53_run box18909_6_gram53_left_eq box18909_6_gram53_right_eq box18909_6_gram54_checked box18909_6_gram57_checked

private def box18909_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram52_right.bind (run row18909Orientation.signs 32 0x7296429621969253647261727691423121303210729642962196729392536172769161727691213032102196649372939253213032102196639561959253615265322130321076936593215363906052729190515031502121303210925321535391))).map Grid.toRows)
private def box18909_6_gram60_run0 : Option (Grid 12) := box18909_6_gram60_run0Rows.map Grid.ofRows
private theorem box18909_6_gram60_run0_eq : (box18909_6_gram52_right.bind (run row18909Orientation.signs 32 0x7296429621969253647261727691423121303210729642962196729392536172769161727691213032102196649372939253213032102196639561959253615265322130321076936593215363906052729190515031502121303210925321535391)) = box18909_6_gram60_run0 := by decide +kernel

private def box18909_6_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram60_run0.bind (run row18909Orientation.signs 17 0x72964296219692536472617276914231213032107296429621967293925361727691))).map Grid.toRows)
private def box18909_6_gram60_run32 : Option (Grid 12) := box18909_6_gram60_run32Rows.map Grid.ofRows
private theorem box18909_6_gram60_run32_eq : (box18909_6_gram60_run0.bind (run row18909Orientation.signs 17 0x72964296219692536472617276914231213032107296429621967293925361727691)) = box18909_6_gram60_run32 := by decide +kernel

private theorem box18909_6_gram60_run : box18909_6_gram52_right.bind (run row18909Orientation.signs 49 0x7296429621969253647261727691423121303210729642962196729392536172769161727691213032102196649372939253213032102196639561959253615265322130321076936593215363906052729190515031502121303210925321535391) = box18909_6_gram60_run32 :=
  run_from_eq row18909Orientation.signs 32 17 0x7296429621969253647261727691423121303210729642962196729392536172769161727691213032102196649372939253213032102196639561959253615265322130321076936593215363906052729190515031502121303210925321535391 box18909_6_gram60_run0_eq (box18909_6_gram60_run32_eq)

private def box18909_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram60_run32 0 0 5 9 (41916070096820) false).map Grid.toRows)
private def box18909_6_gram60_left : Option (Grid 12) := box18909_6_gram60_leftRows.map Grid.ofRows
private theorem box18909_6_gram60_left_eq : splitChild? row18909Orientation.signs box18909_6_gram60_run32 0 0 5 9 (41916070096820) false = box18909_6_gram60_left := by decide +kernel

private def box18909_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram60_run32 0 0 5 9 (41916070096820) true).map Grid.toRows)
private def box18909_6_gram60_right : Option (Grid 12) := box18909_6_gram60_rightRows.map Grid.ofRows
private theorem box18909_6_gram60_right_eq : splitChild? row18909Orientation.signs box18909_6_gram60_run32 0 0 5 9 (41916070096820) true = box18909_6_gram60_right := by decide +kernel

private def box18909_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram60_left.bind (run row18909Orientation.signs 32 0x985398628532854182318640213032108296869586949853925385438143543260324051432185402130321054964296219664956395925364726532769142514051854132107296219643957293925354915391))).map Grid.toRows)
private def box18909_6_gram61_run0 : Option (Grid 12) := box18909_6_gram61_run0Rows.map Grid.ofRows
private theorem box18909_6_gram61_run0_eq : (box18909_6_gram60_left.bind (run row18909Orientation.signs 32 0x985398628532854182318640213032108296869586949853925385438143543260324051432185402130321054964296219664956395925364726532769142514051854132107296219643957293925354915391)) = box18909_6_gram61_run0 := by decide +kernel

private def box18909_6_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram61_run0.bind (run row18909Orientation.signs 10 0x9853986285328541823186402130321082968695))).map Grid.toRows)
private def box18909_6_gram61_run32 : Option (Grid 12) := box18909_6_gram61_run32Rows.map Grid.ofRows
private theorem box18909_6_gram61_run32_eq : (box18909_6_gram61_run0.bind (run row18909Orientation.signs 10 0x9853986285328541823186402130321082968695)) = box18909_6_gram61_run32 := by decide +kernel

private theorem box18909_6_gram61_run : box18909_6_gram60_left.bind (run row18909Orientation.signs 42 0x985398628532854182318640213032108296869586949853925385438143543260324051432185402130321054964296219664956395925364726532769142514051854132107296219643957293925354915391) = box18909_6_gram61_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x985398628532854182318640213032108296869586949853925385438143543260324051432185402130321054964296219664956395925364726532769142514051854132107296219643957293925354915391 box18909_6_gram61_run0_eq (box18909_6_gram61_run32_eq)

def box18909_6_gram61 : Tree 12 := .close 42 0x985398628532854182318640213032108296869586949853925385438143543260324051432185402130321054964296219664956395925364726532769142514051854132107296219643957293925354915391
private theorem box18909_6_gram61_checked : box18909_6_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram60_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram61_run (by decide +kernel)

private def box18909_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram60_right.bind (run row18909Orientation.signs 32 0x91839853986285328132854182318640213032108296649598538653925321538543814365325432603240515431432143808650854085302130321042966395925321536472653260327691405142315031213032107296429663954395729392532153647261726532769154915391729192514231502121303210))).map Grid.toRows)
private def box18909_6_gram62_run0 : Option (Grid 12) := box18909_6_gram62_run0Rows.map Grid.ofRows
private theorem box18909_6_gram62_run0_eq : (box18909_6_gram60_right.bind (run row18909Orientation.signs 32 0x91839853986285328132854182318640213032108296649598538653925321538543814365325432603240515431432143808650854085302130321042966395925321536472653260327691405142315031213032107296429663954395729392532153647261726532769154915391729192514231502121303210)) = box18909_6_gram62_run0 := by decide +kernel

private def box18909_6_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram62_run0.bind (run row18909Orientation.signs 30 0x918398539862853281328541823186402130321082966495985386539253215385438143653254326032405154314321438086508540853021303210))).map Grid.toRows)
private def box18909_6_gram62_run32 : Option (Grid 12) := box18909_6_gram62_run32Rows.map Grid.ofRows
private theorem box18909_6_gram62_run32_eq : (box18909_6_gram62_run0.bind (run row18909Orientation.signs 30 0x918398539862853281328541823186402130321082966495985386539253215385438143653254326032405154314321438086508540853021303210)) = box18909_6_gram62_run32 := by decide +kernel

private theorem box18909_6_gram62_run : box18909_6_gram60_right.bind (run row18909Orientation.signs 62 0x91839853986285328132854182318640213032108296649598538653925321538543814365325432603240515431432143808650854085302130321042966395925321536472653260327691405142315031213032107296429663954395729392532153647261726532769154915391729192514231502121303210) = box18909_6_gram62_run32 :=
  run_from_eq row18909Orientation.signs 32 30 0x91839853986285328132854182318640213032108296649598538653925321538543814365325432603240515431432143808650854085302130321042966395925321536472653260327691405142315031213032107296429663954395729392532153647261726532769154915391729192514231502121303210 box18909_6_gram62_run0_eq (box18909_6_gram62_run32_eq)

def box18909_6_gram62 : Tree 12 := .close 62 0x91839853986285328132854182318640213032108296649598538653925321538543814365325432603240515431432143808650854085302130321042966395925321536472653260327691405142315031213032107296429663954395729392532153647261726532769154915391729192514231502121303210
private theorem box18909_6_gram62_checked : box18909_6_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram60_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram62_run (by decide +kernel)

def box18909_6_gram60 : Tree 12 := .split 49 0x7296429621969253647261727691423121303210729642962196729392536172769161727691213032102196649372939253213032102196639561959253615265322130321076936593215363906052729190515031502121303210925321535391 5 9 (41916070096820) box18909_6_gram61 box18909_6_gram62
private theorem box18909_6_gram60_checked : box18909_6_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram52_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram60_run box18909_6_gram60_left_eq box18909_6_gram60_right_eq box18909_6_gram61_checked box18909_6_gram62_checked

def box18909_6_gram52 : Tree 12 := .split 4 0x6194749143919051 3 9 (-78814278871933) box18909_6_gram53 box18909_6_gram60
private theorem box18909_6_gram52_checked : box18909_6_gram52.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram51_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram52_run box18909_6_gram52_left_eq box18909_6_gram52_right_eq box18909_6_gram53_checked box18909_6_gram60_checked

private def box18909_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram51_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_6_gram63_run0 : Option (Grid 12) := box18909_6_gram63_run0Rows.map Grid.ofRows
private theorem box18909_6_gram63_run0_eq : (box18909_6_gram51_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_6_gram63_run0 := by decide +kernel

private theorem box18909_6_gram63_run : box18909_6_gram51_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_6_gram63_run0 :=
  box18909_6_gram63_run0_eq

private def box18909_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram63_run0 0 0 3 9 (-78814278871933) false).map Grid.toRows)
private def box18909_6_gram63_left : Option (Grid 12) := box18909_6_gram63_leftRows.map Grid.ofRows
private theorem box18909_6_gram63_left_eq : splitChild? row18909Orientation.signs box18909_6_gram63_run0 0 0 3 9 (-78814278871933) false = box18909_6_gram63_left := by decide +kernel

private def box18909_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram63_run0 0 0 3 9 (-78814278871933) true).map Grid.toRows)
private def box18909_6_gram63_right : Option (Grid 12) := box18909_6_gram63_rightRows.map Grid.ofRows
private theorem box18909_6_gram63_right_eq : splitChild? row18909Orientation.signs box18909_6_gram63_run0 0 0 3 9 (-78814278871933) true = box18909_6_gram63_right := by decide +kernel

private def box18909_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram63_left.bind (run row18909Orientation.signs 13 0x3120219661956194645392536152653263976593539143916390))).map Grid.toRows)
private def box18909_6_gram64_run0 : Option (Grid 12) := box18909_6_gram64_run0Rows.map Grid.ofRows
private theorem box18909_6_gram64_run0_eq : (box18909_6_gram63_left.bind (run row18909Orientation.signs 13 0x3120219661956194645392536152653263976593539143916390)) = box18909_6_gram64_run0 := by decide +kernel

private theorem box18909_6_gram64_run : box18909_6_gram63_left.bind (run row18909Orientation.signs 13 0x3120219661956194645392536152653263976593539143916390) = box18909_6_gram64_run0 :=
  box18909_6_gram64_run0_eq

def box18909_6_gram64 : Tree 12 := .close 13 0x3120219661956194645392536152653263976593539143916390
private theorem box18909_6_gram64_checked : box18909_6_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram63_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram64_run (by decide +kernel)

private def box18909_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram63_right.bind (run row18909Orientation.signs 2 0x53914391))).map Grid.toRows)
private def box18909_6_gram65_run0 : Option (Grid 12) := box18909_6_gram65_run0Rows.map Grid.ofRows
private theorem box18909_6_gram65_run0_eq : (box18909_6_gram63_right.bind (run row18909Orientation.signs 2 0x53914391)) = box18909_6_gram65_run0 := by decide +kernel

private theorem box18909_6_gram65_run : box18909_6_gram63_right.bind (run row18909Orientation.signs 2 0x53914391) = box18909_6_gram65_run0 :=
  box18909_6_gram65_run0_eq

private def box18909_6_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram65_run0 0 0 5 9 (41916070096820) false).map Grid.toRows)
private def box18909_6_gram65_left : Option (Grid 12) := box18909_6_gram65_leftRows.map Grid.ofRows
private theorem box18909_6_gram65_left_eq : splitChild? row18909Orientation.signs box18909_6_gram65_run0 0 0 5 9 (41916070096820) false = box18909_6_gram65_left := by decide +kernel

private def box18909_6_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram65_run0 0 0 5 9 (41916070096820) true).map Grid.toRows)
private def box18909_6_gram65_right : Option (Grid 12) := box18909_6_gram65_rightRows.map Grid.ofRows
private theorem box18909_6_gram65_right_eq : splitChild? row18909Orientation.signs box18909_6_gram65_run0 0 0 5 9 (41916070096820) true = box18909_6_gram65_right := by decide +kernel

private def box18909_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram65_left.bind (run row18909Orientation.signs 21 0x216565946194216364536352615265326591639132102196619464936193639263903210925321535391))).map Grid.toRows)
private def box18909_6_gram66_run0 : Option (Grid 12) := box18909_6_gram66_run0Rows.map Grid.ofRows
private theorem box18909_6_gram66_run0_eq : (box18909_6_gram65_left.bind (run row18909Orientation.signs 21 0x216565946194216364536352615265326591639132102196619464936193639263903210925321535391)) = box18909_6_gram66_run0 := by decide +kernel

private theorem box18909_6_gram66_run : box18909_6_gram65_left.bind (run row18909Orientation.signs 21 0x216565946194216364536352615265326591639132102196619464936193639263903210925321535391) = box18909_6_gram66_run0 :=
  box18909_6_gram66_run0_eq

def box18909_6_gram66 : Tree 12 := .close 21 0x216565946194216364536352615265326591639132102196619464936193639263903210925321535391
private theorem box18909_6_gram66_checked : box18909_6_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram65_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram66_run (by decide +kernel)

private def box18909_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram65_right.bind (run row18909Orientation.signs 18 0x219661956194645361526532639121303210219661946593649361936392639092539051))).map Grid.toRows)
private def box18909_6_gram67_run0 : Option (Grid 12) := box18909_6_gram67_run0Rows.map Grid.ofRows
private theorem box18909_6_gram67_run0_eq : (box18909_6_gram65_right.bind (run row18909Orientation.signs 18 0x219661956194645361526532639121303210219661946593649361936392639092539051)) = box18909_6_gram67_run0 := by decide +kernel

private theorem box18909_6_gram67_run : box18909_6_gram65_right.bind (run row18909Orientation.signs 18 0x219661956194645361526532639121303210219661946593649361936392639092539051) = box18909_6_gram67_run0 :=
  box18909_6_gram67_run0_eq

def box18909_6_gram67 : Tree 12 := .close 18 0x219661956194645361526532639121303210219661946593649361936392639092539051
private theorem box18909_6_gram67_checked : box18909_6_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram65_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram67_run (by decide +kernel)

def box18909_6_gram65 : Tree 12 := .split 2 0x53914391 5 9 (41916070096820) box18909_6_gram66 box18909_6_gram67
private theorem box18909_6_gram65_checked : box18909_6_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram63_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram65_run box18909_6_gram65_left_eq box18909_6_gram65_right_eq box18909_6_gram66_checked box18909_6_gram67_checked

def box18909_6_gram63 : Tree 12 := .split 3 0x435154919051 3 9 (-78814278871933) box18909_6_gram64 box18909_6_gram65
private theorem box18909_6_gram63_checked : box18909_6_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram51_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram63_run box18909_6_gram63_left_eq box18909_6_gram63_right_eq box18909_6_gram64_checked box18909_6_gram65_checked

def box18909_6_gram51 : Tree 12 := .split 0 0x0 1 9 (50914250039888) box18909_6_gram52 box18909_6_gram63
private theorem box18909_6_gram51_checked : box18909_6_gram51.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram51_run box18909_6_gram51_left_eq box18909_6_gram51_right_eq box18909_6_gram52_checked box18909_6_gram63_checked

def box18909_6_gram37 : Tree 12 := .split 1 0x6397 5 9 (26452327536879) box18909_6_gram38 box18909_6_gram51
theorem box18909_6_gram37_checked : box18909_6_gram37.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram37_run box18909_6_gram37_left_eq box18909_6_gram37_right_eq box18909_6_gram38_checked box18909_6_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
