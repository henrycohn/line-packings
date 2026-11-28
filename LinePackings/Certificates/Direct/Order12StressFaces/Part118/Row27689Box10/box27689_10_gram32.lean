module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.Bounds

/-! # Gram checks for row 27689 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram31_left.bind (run row27689Orientation.signs 4 0xb481b173b193b387))).map Grid.toRows)
private def box27689_10_gram32_run0 : Option (Grid 12) := box27689_10_gram32_run0Rows.map Grid.ofRows
private theorem box27689_10_gram32_run0_eq : (box27689_10_gram31_left.bind (run row27689Orientation.signs 4 0xb481b173b193b387)) = box27689_10_gram32_run0 := by decide +kernel

private theorem box27689_10_gram32_run : box27689_10_gram31_left.bind (run row27689Orientation.signs 4 0xb481b173b193b387) = box27689_10_gram32_run0 :=
  box27689_10_gram32_run0_eq

private def box27689_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram32_run0 0 0 1 7 (-47045584883691) false).map Grid.toRows)
private def box27689_10_gram32_left : Option (Grid 12) := box27689_10_gram32_leftRows.map Grid.ofRows
private theorem box27689_10_gram32_left_eq : splitChild? row27689Orientation.signs box27689_10_gram32_run0 0 0 1 7 (-47045584883691) false = box27689_10_gram32_left := by decide +kernel

private def box27689_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram32_run0 0 0 1 7 (-47045584883691) true).map Grid.toRows)
private def box27689_10_gram32_right : Option (Grid 12) := box27689_10_gram32_rightRows.map Grid.ofRows
private theorem box27689_10_gram32_right_eq : splitChild? row27689Orientation.signs box27689_10_gram32_run0 0 0 1 7 (-47045584883691) true = box27689_10_gram32_right := by decide +kernel

private def box27689_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram32_left.bind (run row27689Orientation.signs 4 0xa471a187a0877031))).map Grid.toRows)
private def box27689_10_gram33_run0 : Option (Grid 12) := box27689_10_gram33_run0Rows.map Grid.ofRows
private theorem box27689_10_gram33_run0_eq : (box27689_10_gram32_left.bind (run row27689Orientation.signs 4 0xa471a187a0877031)) = box27689_10_gram33_run0 := by decide +kernel

private theorem box27689_10_gram33_run : box27689_10_gram32_left.bind (run row27689Orientation.signs 4 0xa471a187a0877031) = box27689_10_gram33_run0 :=
  box27689_10_gram33_run0_eq

private def box27689_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram33_run0 0 0 3 7 (51004867614646) false).map Grid.toRows)
private def box27689_10_gram33_left : Option (Grid 12) := box27689_10_gram33_leftRows.map Grid.ofRows
private theorem box27689_10_gram33_left_eq : splitChild? row27689Orientation.signs box27689_10_gram33_run0 0 0 3 7 (51004867614646) false = box27689_10_gram33_left := by decide +kernel

private def box27689_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram33_run0 0 0 3 7 (51004867614646) true).map Grid.toRows)
private def box27689_10_gram33_right : Option (Grid 12) := box27689_10_gram33_rightRows.map Grid.ofRows
private theorem box27689_10_gram33_right_eq : splitChild? row27689Orientation.signs box27689_10_gram33_run0 0 0 3 7 (51004867614646) true = box27689_10_gram33_right := by decide +kernel

private def box27689_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram33_left.bind (run row27689Orientation.signs 13 0x4031b4902130b083ba7343714031327043b943a7b38780737031))).map Grid.toRows)
private def box27689_10_gram34_run0 : Option (Grid 12) := box27689_10_gram34_run0Rows.map Grid.ofRows
private theorem box27689_10_gram34_run0_eq : (box27689_10_gram33_left.bind (run row27689Orientation.signs 13 0x4031b4902130b083ba7343714031327043b943a7b38780737031)) = box27689_10_gram34_run0 := by decide +kernel

private theorem box27689_10_gram34_run : box27689_10_gram33_left.bind (run row27689Orientation.signs 13 0x4031b4902130b083ba7343714031327043b943a7b38780737031) = box27689_10_gram34_run0 :=
  box27689_10_gram34_run0_eq

private def box27689_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram34_run0 0 0 1 7 (-58365517893412) false).map Grid.toRows)
private def box27689_10_gram34_left : Option (Grid 12) := box27689_10_gram34_leftRows.map Grid.ofRows
private theorem box27689_10_gram34_left_eq : splitChild? row27689Orientation.signs box27689_10_gram34_run0 0 0 1 7 (-58365517893412) false = box27689_10_gram34_left := by decide +kernel

private def box27689_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram34_run0 0 0 1 7 (-58365517893412) true).map Grid.toRows)
private def box27689_10_gram34_right : Option (Grid 12) := box27689_10_gram34_rightRows.map Grid.ofRows
private theorem box27689_10_gram34_right_eq : splitChild? row27689Orientation.signs box27689_10_gram34_run0 0 0 1 7 (-58365517893412) true = box27689_10_gram34_right := by decide +kernel

private def box27689_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram34_left.bind (run row27689Orientation.signs 32 0x63b996716175763263b99671617597b4b39475a376b26152b7815341973152b6b265b174b2735273b5715471b490914043b9a3b8b38752b6b394b17475a3b083b273b781b5715341b49043b9a3b8b387b175b394b174b083b781b5715471b490b394b17475a3b0832173914390434031b490327043b9a3b8b387b073b781705150415031b394b17454715371b49075a3b083904353714031a3b8b39475a38173807343717031))).map Grid.toRows)
private def box27689_10_gram35_run0 : Option (Grid 12) := box27689_10_gram35_run0Rows.map Grid.ofRows
private theorem box27689_10_gram35_run0_eq : (box27689_10_gram34_left.bind (run row27689Orientation.signs 32 0x63b996716175763263b99671617597b4b39475a376b26152b7815341973152b6b265b174b2735273b5715471b490914043b9a3b8b38752b6b394b17475a3b083b273b781b5715341b49043b9a3b8b387b175b394b174b083b781b5715471b490b394b17475a3b0832173914390434031b490327043b9a3b8b387b073b781705150415031b394b17454715371b49075a3b083904353714031a3b8b39475a38173807343717031)) = box27689_10_gram35_run0 := by decide +kernel

private def box27689_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram35_run0.bind (run row27689Orientation.signs 32 0x63b996716175763263b99671617597b4b39475a376b26152b7815341973152b6b265b174b2735273b5715471b490914043b9a3b8b38752b6b394b17475a3b083b273b781b5715341b49043b9a3b8b387b175b394b174b083b781b5715471b490b394b17475a3))).map Grid.toRows)
private def box27689_10_gram35_run32 : Option (Grid 12) := box27689_10_gram35_run32Rows.map Grid.ofRows
private theorem box27689_10_gram35_run32_eq : (box27689_10_gram35_run0.bind (run row27689Orientation.signs 32 0x63b996716175763263b99671617597b4b39475a376b26152b7815341973152b6b265b174b2735273b5715471b490914043b9a3b8b38752b6b394b17475a3b083b273b781b5715341b49043b9a3b8b387b175b394b174b083b781b5715471b490b394b17475a3)) = box27689_10_gram35_run32 := by decide +kernel

private def box27689_10_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram35_run32.bind (run row27689Orientation.signs 19 0x63b996716175763263b99671617597b4b39475a376b26152b7815341973152b6b265b174b273))).map Grid.toRows)
private def box27689_10_gram35_run64 : Option (Grid 12) := box27689_10_gram35_run64Rows.map Grid.ofRows
private theorem box27689_10_gram35_run64_eq : (box27689_10_gram35_run32.bind (run row27689Orientation.signs 19 0x63b996716175763263b99671617597b4b39475a376b26152b7815341973152b6b265b174b273)) = box27689_10_gram35_run64 := by decide +kernel

private theorem box27689_10_gram35_run : box27689_10_gram34_left.bind (run row27689Orientation.signs 83 0x63b996716175763263b99671617597b4b39475a376b26152b7815341973152b6b265b174b2735273b5715471b490914043b9a3b8b38752b6b394b17475a3b083b273b781b5715341b49043b9a3b8b387b175b394b174b083b781b5715471b490b394b17475a3b0832173914390434031b490327043b9a3b8b387b073b781705150415031b394b17454715371b49075a3b083904353714031a3b8b39475a38173807343717031) = box27689_10_gram35_run64 :=
  run_from_eq row27689Orientation.signs 32 51 0x63b996716175763263b99671617597b4b39475a376b26152b7815341973152b6b265b174b2735273b5715471b490914043b9a3b8b38752b6b394b17475a3b083b273b781b5715341b49043b9a3b8b387b175b394b174b083b781b5715471b490b394b17475a3b0832173914390434031b490327043b9a3b8b387b073b781705150415031b394b17454715371b49075a3b083904353714031a3b8b39475a38173807343717031 box27689_10_gram35_run0_eq (run_from_eq row27689Orientation.signs 32 19 0x63b996716175763263b99671617597b4b39475a376b26152b7815341973152b6b265b174b2735273b5715471b490914043b9a3b8b38752b6b394b17475a3b083b273b781b5715341b49043b9a3b8b387b175b394b174b083b781b5715471b490b394b17475a3 box27689_10_gram35_run32_eq (box27689_10_gram35_run64_eq))

private def box27689_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram35_run64 0 0 3 7 (39801524007494) false).map Grid.toRows)
private def box27689_10_gram35_left : Option (Grid 12) := box27689_10_gram35_leftRows.map Grid.ofRows
private theorem box27689_10_gram35_left_eq : splitChild? row27689Orientation.signs box27689_10_gram35_run64 0 0 3 7 (39801524007494) false = box27689_10_gram35_left := by decide +kernel

private def box27689_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram35_run64 0 0 3 7 (39801524007494) true).map Grid.toRows)
private def box27689_10_gram35_right : Option (Grid 12) := box27689_10_gram35_rightRows.map Grid.ofRows
private theorem box27689_10_gram35_right_eq : splitChild? row27689Orientation.signs box27689_10_gram35_run64 0 0 3 7 (39801524007494) true = box27689_10_gram35_right := by decide +kernel

private def box27689_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram35_left.bind (run row27689Orientation.signs 12 0xb38773b66375b39475a3b783756376537632537143713270))).map Grid.toRows)
private def box27689_10_gram36_run0 : Option (Grid 12) := box27689_10_gram36_run0Rows.map Grid.ofRows
private theorem box27689_10_gram36_run0_eq : (box27689_10_gram35_left.bind (run row27689Orientation.signs 12 0xb38773b66375b39475a3b783756376537632537143713270)) = box27689_10_gram36_run0 := by decide +kernel

private theorem box27689_10_gram36_run : box27689_10_gram35_left.bind (run row27689Orientation.signs 12 0xb38773b66375b39475a3b783756376537632537143713270) = box27689_10_gram36_run0 :=
  box27689_10_gram36_run0_eq

def box27689_10_gram36 : Tree 12 := .close 12 0xb38773b66375b39475a3b783756376537632537143713270
private theorem box27689_10_gram36_checked : box27689_10_gram36.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram36_run (by decide +kernel)

private def box27689_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram35_right.bind (run row27689Orientation.signs 4 0x52b6b27352733270))).map Grid.toRows)
private def box27689_10_gram37_run0 : Option (Grid 12) := box27689_10_gram37_run0Rows.map Grid.ofRows
private theorem box27689_10_gram37_run0_eq : (box27689_10_gram35_right.bind (run row27689Orientation.signs 4 0x52b6b27352733270)) = box27689_10_gram37_run0 := by decide +kernel

private theorem box27689_10_gram37_run : box27689_10_gram35_right.bind (run row27689Orientation.signs 4 0x52b6b27352733270) = box27689_10_gram37_run0 :=
  box27689_10_gram37_run0_eq

def box27689_10_gram37 : Tree 12 := .close 4 0x52b6b27352733270
private theorem box27689_10_gram37_checked : box27689_10_gram37.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram37_run (by decide +kernel)

def box27689_10_gram35 : Tree 12 := .split 83 0x63b996716175763263b99671617597b4b39475a376b26152b7815341973152b6b265b174b2735273b5715471b490914043b9a3b8b38752b6b394b17475a3b083b273b781b5715341b49043b9a3b8b387b175b394b174b083b781b5715471b490b394b17475a3b0832173914390434031b490327043b9a3b8b387b073b781705150415031b394b17454715371b49075a3b083904353714031a3b8b39475a38173807343717031 3 7 (39801524007494) box27689_10_gram36 box27689_10_gram37
private theorem box27689_10_gram35_checked : box27689_10_gram35.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram35_run box27689_10_gram35_left_eq box27689_10_gram35_right_eq box27689_10_gram36_checked box27689_10_gram37_checked

private def box27689_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram34_right.bind (run row27689Orientation.signs 32 0x52b6b573b2735273b562b7815371321081a752b621a5a175b26575a3b193b273a27352732173b562753253713210a3b852b6b265b39475a3b273527321737532b5715371b4902130321052b6b175b39475a3b193b083b573b273527321735371b49021303210a3b8b39475a3b08321735371b490914021303210b39475a3b083217390434031b490327021303210a3b8a187b394b08321738073914343717031))).map Grid.toRows)
private def box27689_10_gram38_run0 : Option (Grid 12) := box27689_10_gram38_run0Rows.map Grid.ofRows
private theorem box27689_10_gram38_run0_eq : (box27689_10_gram34_right.bind (run row27689Orientation.signs 32 0x52b6b573b2735273b562b7815371321081a752b621a5a175b26575a3b193b273a27352732173b562753253713210a3b852b6b265b39475a3b273527321737532b5715371b4902130321052b6b175b39475a3b193b083b573b273527321735371b49021303210a3b8b39475a3b08321735371b490914021303210b39475a3b083217390434031b490327021303210a3b8a187b394b08321738073914343717031)) = box27689_10_gram38_run0 := by decide +kernel

private def box27689_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram38_run0.bind (run row27689Orientation.signs 32 0x52b6b573b2735273b562b7815371321081a752b621a5a175b26575a3b193b273a27352732173b562753253713210a3b852b6b265b39475a3b273527321737532b5715371b4902130321052b6b175b39475a3b193b083b573b273527321735371))).map Grid.toRows)
private def box27689_10_gram38_run32 : Option (Grid 12) := box27689_10_gram38_run32Rows.map Grid.ofRows
private theorem box27689_10_gram38_run32_eq : (box27689_10_gram38_run0.bind (run row27689Orientation.signs 32 0x52b6b573b2735273b562b7815371321081a752b621a5a175b26575a3b193b273a27352732173b562753253713210a3b852b6b265b39475a3b273527321737532b5715371b4902130321052b6b175b39475a3b193b083b573b273527321735371)) = box27689_10_gram38_run32 := by decide +kernel

private def box27689_10_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram38_run32.bind (run row27689Orientation.signs 16 0x52b6b573b2735273b562b7815371321081a752b621a5a175b26575a3b193b273))).map Grid.toRows)
private def box27689_10_gram38_run64 : Option (Grid 12) := box27689_10_gram38_run64Rows.map Grid.ofRows
private theorem box27689_10_gram38_run64_eq : (box27689_10_gram38_run32.bind (run row27689Orientation.signs 16 0x52b6b573b2735273b562b7815371321081a752b621a5a175b26575a3b193b273)) = box27689_10_gram38_run64 := by decide +kernel

private theorem box27689_10_gram38_run : box27689_10_gram34_right.bind (run row27689Orientation.signs 80 0x52b6b573b2735273b562b7815371321081a752b621a5a175b26575a3b193b273a27352732173b562753253713210a3b852b6b265b39475a3b273527321737532b5715371b4902130321052b6b175b39475a3b193b083b573b273527321735371b49021303210a3b8b39475a3b08321735371b490914021303210b39475a3b083217390434031b490327021303210a3b8a187b394b08321738073914343717031) = box27689_10_gram38_run64 :=
  run_from_eq row27689Orientation.signs 32 48 0x52b6b573b2735273b562b7815371321081a752b621a5a175b26575a3b193b273a27352732173b562753253713210a3b852b6b265b39475a3b273527321737532b5715371b4902130321052b6b175b39475a3b193b083b573b273527321735371b49021303210a3b8b39475a3b08321735371b490914021303210b39475a3b083217390434031b490327021303210a3b8a187b394b08321738073914343717031 box27689_10_gram38_run0_eq (run_from_eq row27689Orientation.signs 32 16 0x52b6b573b2735273b562b7815371321081a752b621a5a175b26575a3b193b273a27352732173b562753253713210a3b852b6b265b39475a3b273527321737532b5715371b4902130321052b6b175b39475a3b193b083b573b273527321735371 box27689_10_gram38_run32_eq (box27689_10_gram38_run64_eq))

def box27689_10_gram38 : Tree 12 := .close 80 0x52b6b573b2735273b562b7815371321081a752b621a5a175b26575a3b193b273a27352732173b562753253713210a3b852b6b265b39475a3b273527321737532b5715371b4902130321052b6b175b39475a3b193b083b573b273527321735371b49021303210a3b8b39475a3b08321735371b490914021303210b39475a3b083217390434031b490327021303210a3b8a187b394b08321738073914343717031
private theorem box27689_10_gram38_checked : box27689_10_gram38.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram38_run (by decide +kernel)

def box27689_10_gram34 : Tree 12 := .split 13 0x4031b4902130b083ba7343714031327043b943a7b38780737031 1 7 (-58365517893412) box27689_10_gram35 box27689_10_gram38
private theorem box27689_10_gram34_checked : box27689_10_gram34.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram34_run box27689_10_gram34_left_eq box27689_10_gram34_right_eq box27689_10_gram35_checked box27689_10_gram38_checked

private def box27689_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram33_right.bind (run row27689Orientation.signs 2 0x43a7a387))).map Grid.toRows)
private def box27689_10_gram39_run0 : Option (Grid 12) := box27689_10_gram39_run0Rows.map Grid.ofRows
private theorem box27689_10_gram39_run0_eq : (box27689_10_gram33_right.bind (run row27689Orientation.signs 2 0x43a7a387)) = box27689_10_gram39_run0 := by decide +kernel

private theorem box27689_10_gram39_run : box27689_10_gram33_right.bind (run row27689Orientation.signs 2 0x43a7a387) = box27689_10_gram39_run0 :=
  box27689_10_gram39_run0_eq

private def box27689_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram39_run0 0 0 1 7 (-58365517893412) false).map Grid.toRows)
private def box27689_10_gram39_left : Option (Grid 12) := box27689_10_gram39_leftRows.map Grid.ofRows
private theorem box27689_10_gram39_left_eq : splitChild? row27689Orientation.signs box27689_10_gram39_run0 0 0 1 7 (-58365517893412) false = box27689_10_gram39_left := by decide +kernel

private def box27689_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram39_run0 0 0 1 7 (-58365517893412) true).map Grid.toRows)
private def box27689_10_gram39_right : Option (Grid 12) := box27689_10_gram39_rightRows.map Grid.ofRows
private theorem box27689_10_gram39_right_eq : splitChild? row27689Orientation.signs box27689_10_gram39_run0 0 0 1 7 (-58365517893412) true = box27689_10_gram39_right := by decide +kernel

private def box27689_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram39_left.bind (run row27689Orientation.signs 3 0x914040314371))).map Grid.toRows)
private def box27689_10_gram40_run0 : Option (Grid 12) := box27689_10_gram40_run0Rows.map Grid.ofRows
private theorem box27689_10_gram40_run0_eq : (box27689_10_gram39_left.bind (run row27689Orientation.signs 3 0x914040314371)) = box27689_10_gram40_run0 := by decide +kernel

private theorem box27689_10_gram40_run : box27689_10_gram39_left.bind (run row27689Orientation.signs 3 0x914040314371) = box27689_10_gram40_run0 :=
  box27689_10_gram40_run0_eq

private def box27689_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram40_run0 0 0 3 7 (62208211221798) false).map Grid.toRows)
private def box27689_10_gram40_left : Option (Grid 12) := box27689_10_gram40_leftRows.map Grid.ofRows
private theorem box27689_10_gram40_left_eq : splitChild? row27689Orientation.signs box27689_10_gram40_run0 0 0 3 7 (62208211221798) false = box27689_10_gram40_left := by decide +kernel

private def box27689_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram40_run0 0 0 3 7 (62208211221798) true).map Grid.toRows)
private def box27689_10_gram40_right : Option (Grid 12) := box27689_10_gram40_rightRows.map Grid.ofRows
private theorem box27689_10_gram40_right_eq : splitChild? row27689Orientation.signs box27689_10_gram40_run0 0 0 3 7 (62208211221798) true = box27689_10_gram40_right := by decide +kernel

private def box27689_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram40_left.bind (run row27689Orientation.signs 32 0x63b96175b072763276b19671b26163b9b1766175763276b1967163b96175763276b1967163b961757632967163b9617596717621617575a35371762161757621617575a361a5a65376b2635252b697b4b1935273b57153719741b4909140b17575a3b193b083b273a173217391436372537140313270b387a38775a3807343717031))).map Grid.toRows)
private def box27689_10_gram41_run0 : Option (Grid 12) := box27689_10_gram41_run0Rows.map Grid.ofRows
private theorem box27689_10_gram41_run0_eq : (box27689_10_gram40_left.bind (run row27689Orientation.signs 32 0x63b96175b072763276b19671b26163b9b1766175763276b1967163b96175763276b1967163b961757632967163b9617596717621617575a35371762161757621617575a361a5a65376b2635252b697b4b1935273b57153719741b4909140b17575a3b193b083b273a173217391436372537140313270b387a38775a3807343717031)) = box27689_10_gram41_run0 := by decide +kernel

private def box27689_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram41_run0.bind (run row27689Orientation.signs 32 0x63b96175b072763276b19671b26163b9b1766175763276b1967163b96175763276b1967163b961757632967163b9617596717621617575a353717621617576216175))).map Grid.toRows)
private def box27689_10_gram41_run32 : Option (Grid 12) := box27689_10_gram41_run32Rows.map Grid.ofRows
private theorem box27689_10_gram41_run32_eq : (box27689_10_gram41_run0.bind (run row27689Orientation.signs 32 0x63b96175b072763276b19671b26163b9b1766175763276b1967163b96175763276b1967163b961757632967163b9617596717621617575a353717621617576216175)) = box27689_10_gram41_run32 := by decide +kernel

private def box27689_10_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram41_run32.bind (run row27689Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27689_10_gram41_run64 : Option (Grid 12) := box27689_10_gram41_run64Rows.map Grid.ofRows
private theorem box27689_10_gram41_run64_eq : (box27689_10_gram41_run32.bind (run row27689Orientation.signs 1 0x63b9)) = box27689_10_gram41_run64 := by decide +kernel

private theorem box27689_10_gram41_run : box27689_10_gram40_left.bind (run row27689Orientation.signs 65 0x63b96175b072763276b19671b26163b9b1766175763276b1967163b96175763276b1967163b961757632967163b9617596717621617575a35371762161757621617575a361a5a65376b2635252b697b4b1935273b57153719741b4909140b17575a3b193b083b273a173217391436372537140313270b387a38775a3807343717031) = box27689_10_gram41_run64 :=
  run_from_eq row27689Orientation.signs 32 33 0x63b96175b072763276b19671b26163b9b1766175763276b1967163b96175763276b1967163b961757632967163b9617596717621617575a35371762161757621617575a361a5a65376b2635252b697b4b1935273b57153719741b4909140b17575a3b193b083b273a173217391436372537140313270b387a38775a3807343717031 box27689_10_gram41_run0_eq (run_from_eq row27689Orientation.signs 32 1 0x63b96175b072763276b19671b26163b9b1766175763276b1967163b96175763276b1967163b961757632967163b9617596717621617575a353717621617576216175 box27689_10_gram41_run32_eq (box27689_10_gram41_run64_eq))

private def box27689_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram41_run64 0 0 1 7 (-64025484398272) false).map Grid.toRows)
private def box27689_10_gram41_left : Option (Grid 12) := box27689_10_gram41_leftRows.map Grid.ofRows
private theorem box27689_10_gram41_left_eq : splitChild? row27689Orientation.signs box27689_10_gram41_run64 0 0 1 7 (-64025484398272) false = box27689_10_gram41_left := by decide +kernel

private def box27689_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram41_run64 0 0 1 7 (-64025484398272) true).map Grid.toRows)
private def box27689_10_gram41_right : Option (Grid 12) := box27689_10_gram41_rightRows.map Grid.ofRows
private theorem box27689_10_gram41_right_eq : splitChild? row27689Orientation.signs box27689_10_gram41_run64 0 0 1 7 (-64025484398272) true = box27689_10_gram41_right := by decide +kernel

private def box27689_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram41_left.bind (run row27689Orientation.signs 8 0x763276b1327063b9b394b1747031b490))).map Grid.toRows)
private def box27689_10_gram42_run0 : Option (Grid 12) := box27689_10_gram42_run0Rows.map Grid.ofRows
private theorem box27689_10_gram42_run0_eq : (box27689_10_gram41_left.bind (run row27689Orientation.signs 8 0x763276b1327063b9b394b1747031b490)) = box27689_10_gram42_run0 := by decide +kernel

private theorem box27689_10_gram42_run : box27689_10_gram41_left.bind (run row27689Orientation.signs 8 0x763276b1327063b9b394b1747031b490) = box27689_10_gram42_run0 :=
  box27689_10_gram42_run0_eq

def box27689_10_gram42 : Tree 12 := .close 8 0x763276b1327063b9b394b1747031b490
private theorem box27689_10_gram42_checked : box27689_10_gram42.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram42_run (by decide +kernel)

private def box27689_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram41_right.bind (run row27689Orientation.signs 19 0xb7617630631063b961b76175b394b17475a360736072763276b196715371437197417031b490))).map Grid.toRows)
private def box27689_10_gram43_run0 : Option (Grid 12) := box27689_10_gram43_run0Rows.map Grid.ofRows
private theorem box27689_10_gram43_run0_eq : (box27689_10_gram41_right.bind (run row27689Orientation.signs 19 0xb7617630631063b961b76175b394b17475a360736072763276b196715371437197417031b490)) = box27689_10_gram43_run0 := by decide +kernel

private theorem box27689_10_gram43_run : box27689_10_gram41_right.bind (run row27689Orientation.signs 19 0xb7617630631063b961b76175b394b17475a360736072763276b196715371437197417031b490) = box27689_10_gram43_run0 :=
  box27689_10_gram43_run0_eq

def box27689_10_gram43 : Tree 12 := .close 19 0xb7617630631063b961b76175b394b17475a360736072763276b196715371437197417031b490
private theorem box27689_10_gram43_checked : box27689_10_gram43.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram43_run (by decide +kernel)

def box27689_10_gram41 : Tree 12 := .split 65 0x63b96175b072763276b19671b26163b9b1766175763276b1967163b96175763276b1967163b961757632967163b9617596717621617575a35371762161757621617575a361a5a65376b2635252b697b4b1935273b57153719741b4909140b17575a3b193b083b273a173217391436372537140313270b387a38775a3807343717031 1 7 (-64025484398272) box27689_10_gram42 box27689_10_gram43
private theorem box27689_10_gram41_checked : box27689_10_gram41.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram41_run box27689_10_gram41_left_eq box27689_10_gram41_right_eq box27689_10_gram42_checked box27689_10_gram43_checked

private def box27689_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram40_right.bind (run row27689Orientation.signs 32 0x6175763263b976b1967163756175763263b995b69671617575a3537176216375b1756175762161757621617561a575a3a653635252735371974075a3b193827321736372b571537140313270b387a387a18775a3b1938173914343717031))).map Grid.toRows)
private def box27689_10_gram44_run0 : Option (Grid 12) := box27689_10_gram44_run0Rows.map Grid.ofRows
private theorem box27689_10_gram44_run0_eq : (box27689_10_gram40_right.bind (run row27689Orientation.signs 32 0x6175763263b976b1967163756175763263b995b69671617575a3537176216375b1756175762161757621617561a575a3a653635252735371974075a3b193827321736372b571537140313270b387a387a18775a3b1938173914343717031)) = box27689_10_gram44_run0 := by decide +kernel

private def box27689_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram44_run0.bind (run row27689Orientation.signs 15 0x6175763263b976b1967163756175763263b995b69671617575a353717621))).map Grid.toRows)
private def box27689_10_gram44_run32 : Option (Grid 12) := box27689_10_gram44_run32Rows.map Grid.ofRows
private theorem box27689_10_gram44_run32_eq : (box27689_10_gram44_run0.bind (run row27689Orientation.signs 15 0x6175763263b976b1967163756175763263b995b69671617575a353717621)) = box27689_10_gram44_run32 := by decide +kernel

private theorem box27689_10_gram44_run : box27689_10_gram40_right.bind (run row27689Orientation.signs 47 0x6175763263b976b1967163756175763263b995b69671617575a3537176216375b1756175762161757621617561a575a3a653635252735371974075a3b193827321736372b571537140313270b387a387a18775a3b1938173914343717031) = box27689_10_gram44_run32 :=
  run_from_eq row27689Orientation.signs 32 15 0x6175763263b976b1967163756175763263b995b69671617575a3537176216375b1756175762161757621617561a575a3a653635252735371974075a3b193827321736372b571537140313270b387a387a18775a3b1938173914343717031 box27689_10_gram44_run0_eq (box27689_10_gram44_run32_eq)

private def box27689_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram44_run32 0 0 1 7 (-64025484398272) false).map Grid.toRows)
private def box27689_10_gram44_left : Option (Grid 12) := box27689_10_gram44_leftRows.map Grid.ofRows
private theorem box27689_10_gram44_left_eq : splitChild? row27689Orientation.signs box27689_10_gram44_run32 0 0 1 7 (-64025484398272) false = box27689_10_gram44_left := by decide +kernel

private def box27689_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram44_run32 0 0 1 7 (-64025484398272) true).map Grid.toRows)
private def box27689_10_gram44_right : Option (Grid 12) := box27689_10_gram44_rightRows.map Grid.ofRows
private theorem box27689_10_gram44_right_eq : splitChild? row27689Orientation.signs box27689_10_gram44_run32 0 0 1 7 (-64025484398272) true = box27689_10_gram44_right := by decide +kernel

private def box27689_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram44_left.bind (run row27689Orientation.signs 32 0x70b660b4b084b0646493968363726072763286b176b164717621b4903270984063b9b176648596756175975475a3b193b083857321738073954391439043b0728471547153714371b261973170318621))).map Grid.toRows)
private def box27689_10_gram45_run0 : Option (Grid 12) := box27689_10_gram45_run0Rows.map Grid.ofRows
private theorem box27689_10_gram45_run0_eq : (box27689_10_gram44_left.bind (run row27689Orientation.signs 32 0x70b660b4b084b0646493968363726072763286b176b164717621b4903270984063b9b176648596756175975475a3b193b083857321738073954391439043b0728471547153714371b261973170318621)) = box27689_10_gram45_run0 := by decide +kernel

private def box27689_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram45_run0.bind (run row27689Orientation.signs 8 0x70b660b4b084b0646493968363726072))).map Grid.toRows)
private def box27689_10_gram45_run32 : Option (Grid 12) := box27689_10_gram45_run32Rows.map Grid.ofRows
private theorem box27689_10_gram45_run32_eq : (box27689_10_gram45_run0.bind (run row27689Orientation.signs 8 0x70b660b4b084b0646493968363726072)) = box27689_10_gram45_run32 := by decide +kernel

private theorem box27689_10_gram45_run : box27689_10_gram44_left.bind (run row27689Orientation.signs 40 0x70b660b4b084b0646493968363726072763286b176b164717621b4903270984063b9b176648596756175975475a3b193b083857321738073954391439043b0728471547153714371b261973170318621) = box27689_10_gram45_run32 :=
  run_from_eq row27689Orientation.signs 32 8 0x70b660b4b084b0646493968363726072763286b176b164717621b4903270984063b9b176648596756175975475a3b193b083857321738073954391439043b0728471547153714371b261973170318621 box27689_10_gram45_run0_eq (box27689_10_gram45_run32_eq)

def box27689_10_gram45 : Tree 12 := .close 40 0x70b660b4b084b0646493968363726072763286b176b164717621b4903270984063b9b176648596756175975475a3b193b083857321738073954391439043b0728471547153714371b261973170318621
private theorem box27689_10_gram45_checked : box27689_10_gram45.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram45_run (by decide +kernel)

private def box27689_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram44_right.bind (run row27689Orientation.signs 32 0x806464938063964363726072763286b176b1b78140318621327063b9b1766485967563756175975475a3b193817380739543914386b176b185715471537143719731703186217621))).map Grid.toRows)
private def box27689_10_gram46_run0 : Option (Grid 12) := box27689_10_gram46_run0Rows.map Grid.ofRows
private theorem box27689_10_gram46_run0_eq : (box27689_10_gram44_right.bind (run row27689Orientation.signs 32 0x806464938063964363726072763286b176b1b78140318621327063b9b1766485967563756175975475a3b193817380739543914386b176b185715471537143719731703186217621)) = box27689_10_gram46_run0 := by decide +kernel

private def box27689_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram46_run0.bind (run row27689Orientation.signs 4 0x8064649380639643))).map Grid.toRows)
private def box27689_10_gram46_run32 : Option (Grid 12) := box27689_10_gram46_run32Rows.map Grid.ofRows
private theorem box27689_10_gram46_run32_eq : (box27689_10_gram46_run0.bind (run row27689Orientation.signs 4 0x8064649380639643)) = box27689_10_gram46_run32 := by decide +kernel

private theorem box27689_10_gram46_run : box27689_10_gram44_right.bind (run row27689Orientation.signs 36 0x806464938063964363726072763286b176b1b78140318621327063b9b1766485967563756175975475a3b193817380739543914386b176b185715471537143719731703186217621) = box27689_10_gram46_run32 :=
  run_from_eq row27689Orientation.signs 32 4 0x806464938063964363726072763286b176b1b78140318621327063b9b1766485967563756175975475a3b193817380739543914386b176b185715471537143719731703186217621 box27689_10_gram46_run0_eq (box27689_10_gram46_run32_eq)

def box27689_10_gram46 : Tree 12 := .close 36 0x806464938063964363726072763286b176b1b78140318621327063b9b1766485967563756175975475a3b193817380739543914386b176b185715471537143719731703186217621
private theorem box27689_10_gram46_checked : box27689_10_gram46.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram46_run (by decide +kernel)

def box27689_10_gram44 : Tree 12 := .split 47 0x6175763263b976b1967163756175763263b995b69671617575a3537176216375b1756175762161757621617561a575a3a653635252735371974075a3b193827321736372b571537140313270b387a387a18775a3b1938173914343717031 1 7 (-64025484398272) box27689_10_gram45 box27689_10_gram46
private theorem box27689_10_gram44_checked : box27689_10_gram44.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram44_run box27689_10_gram44_left_eq box27689_10_gram44_right_eq box27689_10_gram45_checked box27689_10_gram46_checked

def box27689_10_gram40 : Tree 12 := .split 3 0x914040314371 3 7 (62208211221798) box27689_10_gram41 box27689_10_gram44
private theorem box27689_10_gram40_checked : box27689_10_gram40.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram40_run box27689_10_gram40_left_eq box27689_10_gram40_right_eq box27689_10_gram41_checked box27689_10_gram44_checked

private def box27689_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram39_right.bind (run row27689Orientation.signs 2 0x75a37031))).map Grid.toRows)
private def box27689_10_gram47_run0 : Option (Grid 12) := box27689_10_gram47_run0Rows.map Grid.ofRows
private theorem box27689_10_gram47_run0_eq : (box27689_10_gram39_right.bind (run row27689Orientation.signs 2 0x75a37031)) = box27689_10_gram47_run0 := by decide +kernel

private theorem box27689_10_gram47_run : box27689_10_gram39_right.bind (run row27689Orientation.signs 2 0x75a37031) = box27689_10_gram47_run0 :=
  box27689_10_gram47_run0_eq

private def box27689_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram47_run0 0 0 3 7 (62208211221798) false).map Grid.toRows)
private def box27689_10_gram47_left : Option (Grid 12) := box27689_10_gram47_leftRows.map Grid.ofRows
private theorem box27689_10_gram47_left_eq : splitChild? row27689Orientation.signs box27689_10_gram47_run0 0 0 3 7 (62208211221798) false = box27689_10_gram47_left := by decide +kernel

private def box27689_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram47_run0 0 0 3 7 (62208211221798) true).map Grid.toRows)
private def box27689_10_gram47_right : Option (Grid 12) := box27689_10_gram47_rightRows.map Grid.ofRows
private theorem box27689_10_gram47_right_eq : splitChild? row27689Orientation.signs box27689_10_gram47_run0 0 0 3 7 (62208211221798) true = box27689_10_gram47_right := by decide +kernel

private def box27689_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram47_left.bind (run row27689Orientation.signs 27 0x715252b675a3b573b27352732173b562537132a052b6b26575a3b573b273a2735273a07332a0b387a38775a3a273a073537170313270))).map Grid.toRows)
private def box27689_10_gram48_run0 : Option (Grid 12) := box27689_10_gram48_run0Rows.map Grid.ofRows
private theorem box27689_10_gram48_run0_eq : (box27689_10_gram47_left.bind (run row27689Orientation.signs 27 0x715252b675a3b573b27352732173b562537132a052b6b26575a3b573b273a2735273a07332a0b387a38775a3a273a073537170313270)) = box27689_10_gram48_run0 := by decide +kernel

private theorem box27689_10_gram48_run : box27689_10_gram47_left.bind (run row27689Orientation.signs 27 0x715252b675a3b573b27352732173b562537132a052b6b26575a3b573b273a2735273a07332a0b387a38775a3a273a073537170313270) = box27689_10_gram48_run0 :=
  box27689_10_gram48_run0_eq

def box27689_10_gram48 : Tree 12 := .close 27 0x715252b675a3b573b27352732173b562537132a052b6b26575a3b573b273a2735273a07332a0b387a38775a3a273a073537170313270
private theorem box27689_10_gram48_checked : box27689_10_gram48.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram48_run (by decide +kernel)

private def box27689_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram47_right.bind (run row27689Orientation.signs 32 0xb76575b4b574b56276527532b781b28154717621b49052b621a5b1756175b265b083b573b273a2735273b1732173b072b562b2a852b6b375b26575a3ba73b573827352738073b562537170515031762132a0b2a852b6b3756175b26575a3b573b273a2738273527350736152537132a052b675a352a3ba73b273a2732173a073b571537140313270b387a387a187b17575a3b1738173537143717031))).map Grid.toRows)
private def box27689_10_gram49_run0 : Option (Grid 12) := box27689_10_gram49_run0Rows.map Grid.ofRows
private theorem box27689_10_gram49_run0_eq : (box27689_10_gram47_right.bind (run row27689Orientation.signs 32 0xb76575b4b574b56276527532b781b28154717621b49052b621a5b1756175b265b083b573b273a2735273b1732173b072b562b2a852b6b375b26575a3ba73b573827352738073b562537170515031762132a0b2a852b6b3756175b26575a3b573b273a2738273527350736152537132a052b675a352a3ba73b273a2732173a073b571537140313270b387a387a187b17575a3b1738173537143717031)) = box27689_10_gram49_run0 := by decide +kernel

private def box27689_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram49_run0.bind (run row27689Orientation.signs 32 0xb76575b4b574b56276527532b781b28154717621b49052b621a5b1756175b265b083b573b273a2735273b1732173b072b562b2a852b6b375b26575a3ba73b573827352738073b562537170515031762132a0b2a852b6b3756175b265))).map Grid.toRows)
private def box27689_10_gram49_run32 : Option (Grid 12) := box27689_10_gram49_run32Rows.map Grid.ofRows
private theorem box27689_10_gram49_run32_eq : (box27689_10_gram49_run0.bind (run row27689Orientation.signs 32 0xb76575b4b574b56276527532b781b28154717621b49052b621a5b1756175b265b083b573b273a2735273b1732173b072b562b2a852b6b375b26575a3ba73b573827352738073b562537170515031762132a0b2a852b6b3756175b265)) = box27689_10_gram49_run32 := by decide +kernel

private def box27689_10_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram49_run32.bind (run row27689Orientation.signs 14 0xb76575b4b574b56276527532b781b28154717621b49052b621a5b175))).map Grid.toRows)
private def box27689_10_gram49_run64 : Option (Grid 12) := box27689_10_gram49_run64Rows.map Grid.ofRows
private theorem box27689_10_gram49_run64_eq : (box27689_10_gram49_run32.bind (run row27689Orientation.signs 14 0xb76575b4b574b56276527532b781b28154717621b49052b621a5b175)) = box27689_10_gram49_run64 := by decide +kernel

private theorem box27689_10_gram49_run : box27689_10_gram47_right.bind (run row27689Orientation.signs 78 0xb76575b4b574b56276527532b781b28154717621b49052b621a5b1756175b265b083b573b273a2735273b1732173b072b562b2a852b6b375b26575a3ba73b573827352738073b562537170515031762132a0b2a852b6b3756175b26575a3b573b273a2738273527350736152537132a052b675a352a3ba73b273a2732173a073b571537140313270b387a387a187b17575a3b1738173537143717031) = box27689_10_gram49_run64 :=
  run_from_eq row27689Orientation.signs 32 46 0xb76575b4b574b56276527532b781b28154717621b49052b621a5b1756175b265b083b573b273a2735273b1732173b072b562b2a852b6b375b26575a3ba73b573827352738073b562537170515031762132a0b2a852b6b3756175b26575a3b573b273a2738273527350736152537132a052b675a352a3ba73b273a2732173a073b571537140313270b387a387a187b17575a3b1738173537143717031 box27689_10_gram49_run0_eq (run_from_eq row27689Orientation.signs 32 14 0xb76575b4b574b56276527532b781b28154717621b49052b621a5b1756175b265b083b573b273a2735273b1732173b072b562b2a852b6b375b26575a3ba73b573827352738073b562537170515031762132a0b2a852b6b3756175b265 box27689_10_gram49_run32_eq (box27689_10_gram49_run64_eq))

def box27689_10_gram49 : Tree 12 := .close 78 0xb76575b4b574b56276527532b781b28154717621b49052b621a5b1756175b265b083b573b273a2735273b1732173b072b562b2a852b6b375b26575a3ba73b573827352738073b562537170515031762132a0b2a852b6b3756175b26575a3b573b273a2738273527350736152537132a052b675a352a3ba73b273a2732173a073b571537140313270b387a387a187b17575a3b1738173537143717031
private theorem box27689_10_gram49_checked : box27689_10_gram49.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram49_run (by decide +kernel)

def box27689_10_gram47 : Tree 12 := .split 2 0x75a37031 3 7 (62208211221798) box27689_10_gram48 box27689_10_gram49
private theorem box27689_10_gram47_checked : box27689_10_gram47.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram47_run box27689_10_gram47_left_eq box27689_10_gram47_right_eq box27689_10_gram48_checked box27689_10_gram49_checked

def box27689_10_gram39 : Tree 12 := .split 2 0x43a7a387 1 7 (-58365517893412) box27689_10_gram40 box27689_10_gram47
private theorem box27689_10_gram39_checked : box27689_10_gram39.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram39_run box27689_10_gram39_left_eq box27689_10_gram39_right_eq box27689_10_gram40_checked box27689_10_gram47_checked

def box27689_10_gram33 : Tree 12 := .split 4 0xa471a187a0877031 3 7 (51004867614646) box27689_10_gram34 box27689_10_gram39
private theorem box27689_10_gram33_checked : box27689_10_gram33.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram33_run box27689_10_gram33_left_eq box27689_10_gram33_right_eq box27689_10_gram34_checked box27689_10_gram39_checked

private def box27689_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram32_right.bind (run row27689Orientation.signs 4 0x21303270a0877031))).map Grid.toRows)
private def box27689_10_gram50_run0 : Option (Grid 12) := box27689_10_gram50_run0Rows.map Grid.ofRows
private theorem box27689_10_gram50_run0_eq : (box27689_10_gram32_right.bind (run row27689Orientation.signs 4 0x21303270a0877031)) = box27689_10_gram50_run0 := by decide +kernel

private theorem box27689_10_gram50_run : box27689_10_gram32_right.bind (run row27689Orientation.signs 4 0x21303270a0877031) = box27689_10_gram50_run0 :=
  box27689_10_gram50_run0_eq

private def box27689_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram50_run0 0 0 3 7 (51004867614646) false).map Grid.toRows)
private def box27689_10_gram50_left : Option (Grid 12) := box27689_10_gram50_leftRows.map Grid.ofRows
private theorem box27689_10_gram50_left_eq : splitChild? row27689Orientation.signs box27689_10_gram50_run0 0 0 3 7 (51004867614646) false = box27689_10_gram50_left := by decide +kernel

private def box27689_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram50_run0 0 0 3 7 (51004867614646) true).map Grid.toRows)
private def box27689_10_gram50_right : Option (Grid 12) := box27689_10_gram50_rightRows.map Grid.ofRows
private theorem box27689_10_gram50_right_eq : splitChild? row27689Orientation.signs box27689_10_gram50_run0 0 0 3 7 (51004867614646) true = box27689_10_gram50_right := by decide +kernel

private def box27689_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram50_left.bind (run row27689Orientation.signs 24 0xa175753253713210a18752b6b27352732173b5712130321075a3217353712130321075a3b173217321303210b3872173))).map Grid.toRows)
private def box27689_10_gram51_run0 : Option (Grid 12) := box27689_10_gram51_run0Rows.map Grid.ofRows
private theorem box27689_10_gram51_run0_eq : (box27689_10_gram50_left.bind (run row27689Orientation.signs 24 0xa175753253713210a18752b6b27352732173b5712130321075a3217353712130321075a3b173217321303210b3872173)) = box27689_10_gram51_run0 := by decide +kernel

private theorem box27689_10_gram51_run : box27689_10_gram50_left.bind (run row27689Orientation.signs 24 0xa175753253713210a18752b6b27352732173b5712130321075a3217353712130321075a3b173217321303210b3872173) = box27689_10_gram51_run0 :=
  box27689_10_gram51_run0_eq

def box27689_10_gram51 : Tree 12 := .close 24 0xa175753253713210a18752b6b27352732173b5712130321075a3217353712130321075a3b173217321303210b3872173
private theorem box27689_10_gram51_checked : box27689_10_gram51.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram51_run (by decide +kernel)

private def box27689_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram50_right.bind (run row27689Orientation.signs 19 0x2173213032102173213032102173213032102173213032102173213075a33270b387a3877031))).map Grid.toRows)
private def box27689_10_gram52_run0 : Option (Grid 12) := box27689_10_gram52_run0Rows.map Grid.ofRows
private theorem box27689_10_gram52_run0_eq : (box27689_10_gram50_right.bind (run row27689Orientation.signs 19 0x2173213032102173213032102173213032102173213032102173213075a33270b387a3877031)) = box27689_10_gram52_run0 := by decide +kernel

private theorem box27689_10_gram52_run : box27689_10_gram50_right.bind (run row27689Orientation.signs 19 0x2173213032102173213032102173213032102173213032102173213075a33270b387a3877031) = box27689_10_gram52_run0 :=
  box27689_10_gram52_run0_eq

private def box27689_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram52_run0 0 0 1 7 (-35725651873971) false).map Grid.toRows)
private def box27689_10_gram52_left : Option (Grid 12) := box27689_10_gram52_leftRows.map Grid.ofRows
private theorem box27689_10_gram52_left_eq : splitChild? row27689Orientation.signs box27689_10_gram52_run0 0 0 1 7 (-35725651873971) false = box27689_10_gram52_left := by decide +kernel

private def box27689_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram52_run0 0 0 1 7 (-35725651873971) true).map Grid.toRows)
private def box27689_10_gram52_right : Option (Grid 12) := box27689_10_gram52_rightRows.map Grid.ofRows
private theorem box27689_10_gram52_right_eq : splitChild? row27689Orientation.signs box27689_10_gram52_run0 0 0 1 7 (-35725651873971) true = box27689_10_gram52_right := by decide +kernel

private def box27689_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram52_left.bind (run row27689Orientation.signs 3 0x75a353717031))).map Grid.toRows)
private def box27689_10_gram53_run0 : Option (Grid 12) := box27689_10_gram53_run0Rows.map Grid.ofRows
private theorem box27689_10_gram53_run0_eq : (box27689_10_gram52_left.bind (run row27689Orientation.signs 3 0x75a353717031)) = box27689_10_gram53_run0 := by decide +kernel

private theorem box27689_10_gram53_run : box27689_10_gram52_left.bind (run row27689Orientation.signs 3 0x75a353717031) = box27689_10_gram53_run0 :=
  box27689_10_gram53_run0_eq

private def box27689_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram53_run0 0 0 3 7 (62208211221798) false).map Grid.toRows)
private def box27689_10_gram53_left : Option (Grid 12) := box27689_10_gram53_leftRows.map Grid.ofRows
private theorem box27689_10_gram53_left_eq : splitChild? row27689Orientation.signs box27689_10_gram53_run0 0 0 3 7 (62208211221798) false = box27689_10_gram53_left := by decide +kernel

private def box27689_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram53_run0 0 0 3 7 (62208211221798) true).map Grid.toRows)
private def box27689_10_gram53_right : Option (Grid 12) := box27689_10_gram53_rightRows.map Grid.ofRows
private theorem box27689_10_gram53_right_eq : splitChild? row27689Orientation.signs box27689_10_gram53_run0 0 0 3 7 (62208211221798) true = box27689_10_gram53_right := by decide +kernel

private def box27689_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram53_left.bind (run row27689Orientation.signs 12 0x52b652a3b573b273a273537132a0b387a387a273a0737031))).map Grid.toRows)
private def box27689_10_gram54_run0 : Option (Grid 12) := box27689_10_gram54_run0Rows.map Grid.ofRows
private theorem box27689_10_gram54_run0_eq : (box27689_10_gram53_left.bind (run row27689Orientation.signs 12 0x52b652a3b573b273a273537132a0b387a387a273a0737031)) = box27689_10_gram54_run0 := by decide +kernel

private theorem box27689_10_gram54_run : box27689_10_gram53_left.bind (run row27689Orientation.signs 12 0x52b652a3b573b273a273537132a0b387a387a273a0737031) = box27689_10_gram54_run0 :=
  box27689_10_gram54_run0_eq

def box27689_10_gram54 : Tree 12 := .close 12 0x52b652a3b573b273a273537132a0b387a387a273a0737031
private theorem box27689_10_gram54_checked : box27689_10_gram54.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram54_run (by decide +kernel)

private def box27689_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram53_right.bind (run row27689Orientation.signs 18 0xa35252b652a3b273a273b57132a0a387b375b17575a3b573a273b173a073537170313270))).map Grid.toRows)
private def box27689_10_gram55_run0 : Option (Grid 12) := box27689_10_gram55_run0Rows.map Grid.ofRows
private theorem box27689_10_gram55_run0_eq : (box27689_10_gram53_right.bind (run row27689Orientation.signs 18 0xa35252b652a3b273a273b57132a0a387b375b17575a3b573a273b173a073537170313270)) = box27689_10_gram55_run0 := by decide +kernel

private theorem box27689_10_gram55_run : box27689_10_gram53_right.bind (run row27689Orientation.signs 18 0xa35252b652a3b273a273b57132a0a387b375b17575a3b573a273b173a073537170313270) = box27689_10_gram55_run0 :=
  box27689_10_gram55_run0_eq

def box27689_10_gram55 : Tree 12 := .close 18 0xa35252b652a3b273a273b57132a0a387b375b17575a3b573a273b173a073537170313270
private theorem box27689_10_gram55_checked : box27689_10_gram55.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram55_run (by decide +kernel)

def box27689_10_gram53 : Tree 12 := .split 3 0x75a353717031 3 7 (62208211221798) box27689_10_gram54 box27689_10_gram55
private theorem box27689_10_gram53_checked : box27689_10_gram53.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram53_run box27689_10_gram53_left_eq box27689_10_gram53_right_eq box27689_10_gram54_checked box27689_10_gram55_checked

private def box27689_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram52_right.bind (run row27689Orientation.signs 28 0x52b6b2735273b562b571b3715371321052b6b26575a3b183b27352732173b571b371537121303210b174817475a3b1732173537121303210))).map Grid.toRows)
private def box27689_10_gram56_run0 : Option (Grid 12) := box27689_10_gram56_run0Rows.map Grid.ofRows
private theorem box27689_10_gram56_run0_eq : (box27689_10_gram52_right.bind (run row27689Orientation.signs 28 0x52b6b2735273b562b571b3715371321052b6b26575a3b183b27352732173b571b371537121303210b174817475a3b1732173537121303210)) = box27689_10_gram56_run0 := by decide +kernel

private theorem box27689_10_gram56_run : box27689_10_gram52_right.bind (run row27689Orientation.signs 28 0x52b6b2735273b562b571b3715371321052b6b26575a3b183b27352732173b571b371537121303210b174817475a3b1732173537121303210) = box27689_10_gram56_run0 :=
  box27689_10_gram56_run0_eq

def box27689_10_gram56 : Tree 12 := .close 28 0x52b6b2735273b562b571b3715371321052b6b26575a3b183b27352732173b571b371537121303210b174817475a3b1732173537121303210
private theorem box27689_10_gram56_checked : box27689_10_gram56.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram56_run (by decide +kernel)

def box27689_10_gram52 : Tree 12 := .split 19 0x2173213032102173213032102173213032102173213032102173213075a33270b387a3877031 1 7 (-35725651873971) box27689_10_gram53 box27689_10_gram56
private theorem box27689_10_gram52_checked : box27689_10_gram52.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram52_run box27689_10_gram52_left_eq box27689_10_gram52_right_eq box27689_10_gram53_checked box27689_10_gram56_checked

def box27689_10_gram50 : Tree 12 := .split 4 0x21303270a0877031 3 7 (51004867614646) box27689_10_gram51 box27689_10_gram52
private theorem box27689_10_gram50_checked : box27689_10_gram50.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram50_run box27689_10_gram50_left_eq box27689_10_gram50_right_eq box27689_10_gram51_checked box27689_10_gram52_checked

def box27689_10_gram32 : Tree 12 := .split 4 0xb481b173b193b387 1 7 (-47045584883691) box27689_10_gram33 box27689_10_gram50
theorem box27689_10_gram32_checked : box27689_10_gram32.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram32_run box27689_10_gram32_left_eq box27689_10_gram32_right_eq box27689_10_gram33_checked box27689_10_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
