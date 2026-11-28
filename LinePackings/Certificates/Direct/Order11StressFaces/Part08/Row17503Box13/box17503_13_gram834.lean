module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram800_right.bind (run row17503Orientation.signs 3 0xa341a041a031))).map Grid.toRows)
private def box17503_13_gram834_run0 : Option (Grid 11) := box17503_13_gram834_run0Rows.map Grid.ofRows
private theorem box17503_13_gram834_run0_eq : (box17503_13_gram800_right.bind (run row17503Orientation.signs 3 0xa341a041a031)) = box17503_13_gram834_run0 := by decide +kernel

private theorem box17503_13_gram834_run : box17503_13_gram800_right.bind (run row17503Orientation.signs 3 0xa341a041a031) = box17503_13_gram834_run0 :=
  box17503_13_gram834_run0_eq

private def box17503_13_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram834_run0 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram834_left : Option (Grid 11) := box17503_13_gram834_leftRows.map Grid.ofRows
private theorem box17503_13_gram834_left_eq : splitChild? row17503Orientation.signs box17503_13_gram834_run0 0 0 8 10 (-125969007956764) false = box17503_13_gram834_left := by decide +kernel

private def box17503_13_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram834_run0 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram834_right : Option (Grid 11) := box17503_13_gram834_rightRows.map Grid.ofRows
private theorem box17503_13_gram834_right_eq : splitChild? row17503Orientation.signs box17503_13_gram834_run0 0 0 8 10 (-125969007956764) true = box17503_13_gram834_right := by decide +kernel

private def box17503_13_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram834_left.bind (run row17503Orientation.signs 8 0x904191a4a981408175a853a891a882a587a184a1))).map Grid.toRows)
private def box17503_13_gram835_run0 : Option (Grid 11) := box17503_13_gram835_run0Rows.map Grid.ofRows
private theorem box17503_13_gram835_run0_eq : (box17503_13_gram834_left.bind (run row17503Orientation.signs 8 0x904191a4a981408175a853a891a882a587a184a1)) = box17503_13_gram835_run0 := by decide +kernel

private def box17503_13_gram835_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram835_run0.bind (run row17503Orientation.signs 2 0x904191a4))).map Grid.toRows)
private def box17503_13_gram835_run8 : Option (Grid 11) := box17503_13_gram835_run8Rows.map Grid.ofRows
private theorem box17503_13_gram835_run8_eq : (box17503_13_gram835_run0.bind (run row17503Orientation.signs 2 0x904191a4)) = box17503_13_gram835_run8 := by decide +kernel

private theorem box17503_13_gram835_run : box17503_13_gram834_left.bind (run row17503Orientation.signs 10 0x904191a4a981408175a853a891a882a587a184a1) = box17503_13_gram835_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x904191a4a981408175a853a891a882a587a184a1 box17503_13_gram835_run0_eq (box17503_13_gram835_run8_eq)

private def box17503_13_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram835_run8 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram835_left : Option (Grid 11) := box17503_13_gram835_leftRows.map Grid.ofRows
private theorem box17503_13_gram835_left_eq : splitChild? row17503Orientation.signs box17503_13_gram835_run8 0 0 1 8 (80014236450439) false = box17503_13_gram835_left := by decide +kernel

private def box17503_13_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram835_run8 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram835_right : Option (Grid 11) := box17503_13_gram835_rightRows.map Grid.ofRows
private theorem box17503_13_gram835_right_eq : splitChild? row17503Orientation.signs box17503_13_gram835_run8 0 0 1 8 (80014236450439) true = box17503_13_gram835_right := by decide +kernel

private def box17503_13_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram835_left.bind (run row17503Orientation.signs 8 0xa98040818671619497819081612091a4a980218084a190818031))).map Grid.toRows)
private def box17503_13_gram836_run0 : Option (Grid 11) := box17503_13_gram836_run0Rows.map Grid.ofRows
private theorem box17503_13_gram836_run0_eq : (box17503_13_gram835_left.bind (run row17503Orientation.signs 8 0xa98040818671619497819081612091a4a980218084a190818031)) = box17503_13_gram836_run0 := by decide +kernel

private def box17503_13_gram836_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram836_run0.bind (run row17503Orientation.signs 5 0xa9804081867161949781))).map Grid.toRows)
private def box17503_13_gram836_run8 : Option (Grid 11) := box17503_13_gram836_run8Rows.map Grid.ofRows
private theorem box17503_13_gram836_run8_eq : (box17503_13_gram836_run0.bind (run row17503Orientation.signs 5 0xa9804081867161949781)) = box17503_13_gram836_run8 := by decide +kernel

private theorem box17503_13_gram836_run : box17503_13_gram835_left.bind (run row17503Orientation.signs 13 0xa98040818671619497819081612091a4a980218084a190818031) = box17503_13_gram836_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa98040818671619497819081612091a4a980218084a190818031 box17503_13_gram836_run0_eq (box17503_13_gram836_run8_eq)

private def box17503_13_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram836_run8 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram836_left : Option (Grid 11) := box17503_13_gram836_leftRows.map Grid.ofRows
private theorem box17503_13_gram836_left_eq : splitChild? row17503Orientation.signs box17503_13_gram836_run8 0 0 1 10 (187858038704699) false = box17503_13_gram836_left := by decide +kernel

private def box17503_13_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram836_run8 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram836_right : Option (Grid 11) := box17503_13_gram836_rightRows.map Grid.ofRows
private theorem box17503_13_gram836_right_eq : splitChild? row17503Orientation.signs box17503_13_gram836_run8 0 0 1 10 (187858038704699) true = box17503_13_gram836_right := by decide +kernel

private def box17503_13_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram836_left.bind (run row17503Orientation.signs 8 0xa42121808240842021984296a285648292816480428082404296605242814081648050a8608484a19271a0314210))).map Grid.toRows)
private def box17503_13_gram837_run0 : Option (Grid 11) := box17503_13_gram837_run0Rows.map Grid.ofRows
private theorem box17503_13_gram837_run0_eq : (box17503_13_gram836_left.bind (run row17503Orientation.signs 8 0xa42121808240842021984296a285648292816480428082404296605242814081648050a8608484a19271a0314210)) = box17503_13_gram837_run0 := by decide +kernel

private def box17503_13_gram837_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram837_run0.bind (run row17503Orientation.signs 8 0xa42121808240842021984296a28564829281648042808240429660524281))).map Grid.toRows)
private def box17503_13_gram837_run8 : Option (Grid 11) := box17503_13_gram837_run8Rows.map Grid.ofRows
private theorem box17503_13_gram837_run8_eq : (box17503_13_gram837_run0.bind (run row17503Orientation.signs 8 0xa42121808240842021984296a28564829281648042808240429660524281)) = box17503_13_gram837_run8 := by decide +kernel

private def box17503_13_gram837_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram837_run8.bind (run row17503Orientation.signs 7 0xa42121808240842021984296a285))).map Grid.toRows)
private def box17503_13_gram837_run16 : Option (Grid 11) := box17503_13_gram837_run16Rows.map Grid.ofRows
private theorem box17503_13_gram837_run16_eq : (box17503_13_gram837_run8.bind (run row17503Orientation.signs 7 0xa42121808240842021984296a285)) = box17503_13_gram837_run16 := by decide +kernel

private theorem box17503_13_gram837_run : box17503_13_gram836_left.bind (run row17503Orientation.signs 23 0xa42121808240842021984296a285648292816480428082404296605242814081648050a8608484a19271a0314210) = box17503_13_gram837_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa42121808240842021984296a285648292816480428082404296605242814081648050a8608484a19271a0314210 box17503_13_gram837_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa42121808240842021984296a28564829281648042808240429660524281 box17503_13_gram837_run8_eq (box17503_13_gram837_run16_eq))

def box17503_13_gram837 : Tree 11 := .close 23 0xa42121808240842021984296a285648292816480428082404296605242814081648050a8608484a19271a0314210
private theorem box17503_13_gram837_checked : box17503_13_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram836_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram837_run (by decide +kernel)

private def box17503_13_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram836_right.bind (run row17503Orientation.signs 8 0x962192809180618021809240824086208420821042962196409691a46194609490626052908140819271a98064804280618091a850a886a791a4608497837183867387a184a142a19381a271a041a0314210))).map Grid.toRows)
private def box17503_13_gram838_run0 : Option (Grid 11) := box17503_13_gram838_run0Rows.map Grid.ofRows
private theorem box17503_13_gram838_run0_eq : (box17503_13_gram836_right.bind (run row17503Orientation.signs 8 0x962192809180618021809240824086208420821042962196409691a46194609490626052908140819271a98064804280618091a850a886a791a4608497837183867387a184a142a19381a271a041a0314210)) = box17503_13_gram838_run0 := by decide +kernel

private def box17503_13_gram838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram838_run0.bind (run row17503Orientation.signs 8 0x962192809180618021809240824086208420821042962196409691a46194609490626052908140819271a98064804280618091a850a886a791a46084978371838673))).map Grid.toRows)
private def box17503_13_gram838_run8 : Option (Grid 11) := box17503_13_gram838_run8Rows.map Grid.ofRows
private theorem box17503_13_gram838_run8_eq : (box17503_13_gram838_run0.bind (run row17503Orientation.signs 8 0x962192809180618021809240824086208420821042962196409691a46194609490626052908140819271a98064804280618091a850a886a791a46084978371838673)) = box17503_13_gram838_run8 := by decide +kernel

private def box17503_13_gram838_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram838_run8.bind (run row17503Orientation.signs 8 0x962192809180618021809240824086208420821042962196409691a46194609490626052908140819271a980648042806180))).map Grid.toRows)
private def box17503_13_gram838_run16 : Option (Grid 11) := box17503_13_gram838_run16Rows.map Grid.ofRows
private theorem box17503_13_gram838_run16_eq : (box17503_13_gram838_run8.bind (run row17503Orientation.signs 8 0x962192809180618021809240824086208420821042962196409691a46194609490626052908140819271a980648042806180)) = box17503_13_gram838_run16 := by decide +kernel

private def box17503_13_gram838_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram838_run16.bind (run row17503Orientation.signs 8 0x962192809180618021809240824086208420821042962196409691a4619460949062))).map Grid.toRows)
private def box17503_13_gram838_run24 : Option (Grid 11) := box17503_13_gram838_run24Rows.map Grid.ofRows
private theorem box17503_13_gram838_run24_eq : (box17503_13_gram838_run16.bind (run row17503Orientation.signs 8 0x962192809180618021809240824086208420821042962196409691a4619460949062)) = box17503_13_gram838_run24 := by decide +kernel

private def box17503_13_gram838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram838_run24.bind (run row17503Orientation.signs 8 0x962192809180618021809240824086208420))).map Grid.toRows)
private def box17503_13_gram838_run32 : Option (Grid 11) := box17503_13_gram838_run32Rows.map Grid.ofRows
private theorem box17503_13_gram838_run32_eq : (box17503_13_gram838_run24.bind (run row17503Orientation.signs 8 0x962192809180618021809240824086208420)) = box17503_13_gram838_run32 := by decide +kernel

private def box17503_13_gram838_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram838_run32.bind (run row17503Orientation.signs 1 0x9621))).map Grid.toRows)
private def box17503_13_gram838_run40 : Option (Grid 11) := box17503_13_gram838_run40Rows.map Grid.ofRows
private theorem box17503_13_gram838_run40_eq : (box17503_13_gram838_run32.bind (run row17503Orientation.signs 1 0x9621)) = box17503_13_gram838_run40 := by decide +kernel

private theorem box17503_13_gram838_run : box17503_13_gram836_right.bind (run row17503Orientation.signs 41 0x962192809180618021809240824086208420821042962196409691a46194609490626052908140819271a98064804280618091a850a886a791a4608497837183867387a184a142a19381a271a041a0314210) = box17503_13_gram838_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x962192809180618021809240824086208420821042962196409691a46194609490626052908140819271a98064804280618091a850a886a791a4608497837183867387a184a142a19381a271a041a0314210 box17503_13_gram838_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x962192809180618021809240824086208420821042962196409691a46194609490626052908140819271a98064804280618091a850a886a791a46084978371838673 box17503_13_gram838_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x962192809180618021809240824086208420821042962196409691a46194609490626052908140819271a980648042806180 box17503_13_gram838_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x962192809180618021809240824086208420821042962196409691a4619460949062 box17503_13_gram838_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x962192809180618021809240824086208420 box17503_13_gram838_run32_eq (box17503_13_gram838_run40_eq)))))

def box17503_13_gram838 : Tree 11 := .close 41 0x962192809180618021809240824086208420821042962196409691a46194609490626052908140819271a98064804280618091a850a886a791a4608497837183867387a184a142a19381a271a041a0314210
private theorem box17503_13_gram838_checked : box17503_13_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram836_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram838_run (by decide +kernel)

def box17503_13_gram836 : Tree 11 := .split 13 0xa98040818671619497819081612091a4a980218084a190818031 1 10 (187858038704699) box17503_13_gram837 box17503_13_gram838
private theorem box17503_13_gram836_checked : box17503_13_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram835_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram836_run box17503_13_gram836_left_eq box17503_13_gram836_right_eq box17503_13_gram837_checked box17503_13_gram838_checked

private def box17503_13_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram835_right.bind (run row17503Orientation.signs 8 0x20a5a285a08550626081867161808240429661946084408186719271425184906480652091a451a46194608454a3605254a19781438190814081a3718490a980648091a851a850a886a751a791a47183508387a184a1a981a081908140818031))).map Grid.toRows)
private def box17503_13_gram839_run0 : Option (Grid 11) := box17503_13_gram839_run0Rows.map Grid.ofRows
private theorem box17503_13_gram839_run0_eq : (box17503_13_gram835_right.bind (run row17503Orientation.signs 8 0x20a5a285a08550626081867161808240429661946084408186719271425184906480652091a451a46194608454a3605254a19781438190814081a3718490a980648091a851a850a886a751a791a47183508387a184a1a981a081908140818031)) = box17503_13_gram839_run0 := by decide +kernel

private def box17503_13_gram839_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram839_run0.bind (run row17503Orientation.signs 8 0x20a5a285a08550626081867161808240429661946084408186719271425184906480652091a451a46194608454a3605254a19781438190814081a3718490a980648091a851a850a886a751a791a47183))).map Grid.toRows)
private def box17503_13_gram839_run8 : Option (Grid 11) := box17503_13_gram839_run8Rows.map Grid.ofRows
private theorem box17503_13_gram839_run8_eq : (box17503_13_gram839_run0.bind (run row17503Orientation.signs 8 0x20a5a285a08550626081867161808240429661946084408186719271425184906480652091a451a46194608454a3605254a19781438190814081a3718490a980648091a851a850a886a751a791a47183)) = box17503_13_gram839_run8 := by decide +kernel

private def box17503_13_gram839_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram839_run8.bind (run row17503Orientation.signs 8 0x20a5a285a08550626081867161808240429661946084408186719271425184906480652091a451a46194608454a3605254a19781438190814081a3718490a980))).map Grid.toRows)
private def box17503_13_gram839_run16 : Option (Grid 11) := box17503_13_gram839_run16Rows.map Grid.ofRows
private theorem box17503_13_gram839_run16_eq : (box17503_13_gram839_run8.bind (run row17503Orientation.signs 8 0x20a5a285a08550626081867161808240429661946084408186719271425184906480652091a451a46194608454a3605254a19781438190814081a3718490a980)) = box17503_13_gram839_run16 := by decide +kernel

private def box17503_13_gram839_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram839_run16.bind (run row17503Orientation.signs 8 0x20a5a285a08550626081867161808240429661946084408186719271425184906480652091a451a46194608454a36052))).map Grid.toRows)
private def box17503_13_gram839_run24 : Option (Grid 11) := box17503_13_gram839_run24Rows.map Grid.ofRows
private theorem box17503_13_gram839_run24_eq : (box17503_13_gram839_run16.bind (run row17503Orientation.signs 8 0x20a5a285a08550626081867161808240429661946084408186719271425184906480652091a451a46194608454a36052)) = box17503_13_gram839_run24 := by decide +kernel

private def box17503_13_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram839_run24.bind (run row17503Orientation.signs 8 0x20a5a285a0855062608186716180824042966194608440818671927142518490))).map Grid.toRows)
private def box17503_13_gram839_run32 : Option (Grid 11) := box17503_13_gram839_run32Rows.map Grid.ofRows
private theorem box17503_13_gram839_run32_eq : (box17503_13_gram839_run24.bind (run row17503Orientation.signs 8 0x20a5a285a0855062608186716180824042966194608440818671927142518490)) = box17503_13_gram839_run32 := by decide +kernel

private def box17503_13_gram839_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram839_run32.bind (run row17503Orientation.signs 8 0x20a5a285a08550626081867161808240))).map Grid.toRows)
private def box17503_13_gram839_run40 : Option (Grid 11) := box17503_13_gram839_run40Rows.map Grid.ofRows
private theorem box17503_13_gram839_run40_eq : (box17503_13_gram839_run32.bind (run row17503Orientation.signs 8 0x20a5a285a08550626081867161808240)) = box17503_13_gram839_run40 := by decide +kernel

private theorem box17503_13_gram839_run : box17503_13_gram835_right.bind (run row17503Orientation.signs 48 0x20a5a285a08550626081867161808240429661946084408186719271425184906480652091a451a46194608454a3605254a19781438190814081a3718490a980648091a851a850a886a751a791a47183508387a184a1a981a081908140818031) = box17503_13_gram839_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x20a5a285a08550626081867161808240429661946084408186719271425184906480652091a451a46194608454a3605254a19781438190814081a3718490a980648091a851a850a886a751a791a47183508387a184a1a981a081908140818031 box17503_13_gram839_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x20a5a285a08550626081867161808240429661946084408186719271425184906480652091a451a46194608454a3605254a19781438190814081a3718490a980648091a851a850a886a751a791a47183 box17503_13_gram839_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x20a5a285a08550626081867161808240429661946084408186719271425184906480652091a451a46194608454a3605254a19781438190814081a3718490a980 box17503_13_gram839_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x20a5a285a08550626081867161808240429661946084408186719271425184906480652091a451a46194608454a36052 box17503_13_gram839_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x20a5a285a0855062608186716180824042966194608440818671927142518490 box17503_13_gram839_run32_eq (box17503_13_gram839_run40_eq)))))

def box17503_13_gram839 : Tree 11 := .close 48 0x20a5a285a08550626081867161808240429661946084408186719271425184906480652091a451a46194608454a3605254a19781438190814081a3718490a980648091a851a850a886a751a791a47183508387a184a1a981a081908140818031
private theorem box17503_13_gram839_checked : box17503_13_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram835_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram839_run (by decide +kernel)

def box17503_13_gram835 : Tree 11 := .split 10 0x904191a4a981408175a853a891a882a587a184a1 1 8 (80014236450439) box17503_13_gram836 box17503_13_gram839
private theorem box17503_13_gram835_checked : box17503_13_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram834_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram835_run box17503_13_gram835_left_eq box17503_13_gram835_right_eq box17503_13_gram836_checked box17503_13_gram839_checked

private def box17503_13_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram834_right.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981))).map Grid.toRows)
private def box17503_13_gram840_run0 : Option (Grid 11) := box17503_13_gram840_run0Rows.map Grid.ofRows
private theorem box17503_13_gram840_run0_eq : (box17503_13_gram834_right.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981)) = box17503_13_gram840_run0 := by decide +kernel

private theorem box17503_13_gram840_run : box17503_13_gram834_right.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981) = box17503_13_gram840_run0 :=
  box17503_13_gram840_run0_eq

private def box17503_13_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram840_run0 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram840_left : Option (Grid 11) := box17503_13_gram840_leftRows.map Grid.ofRows
private theorem box17503_13_gram840_left_eq : splitChild? row17503Orientation.signs box17503_13_gram840_run0 0 0 1 8 (80014236450439) false = box17503_13_gram840_left := by decide +kernel

private def box17503_13_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram840_run0 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram840_right : Option (Grid 11) := box17503_13_gram840_rightRows.map Grid.ofRows
private theorem box17503_13_gram840_right_eq : splitChild? row17503Orientation.signs box17503_13_gram840_run0 0 0 1 8 (80014236450439) true = box17503_13_gram840_right := by decide +kernel

private def box17503_13_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram840_left.bind (run row17503Orientation.signs 6 0xa981904191a4a98140818031))).map Grid.toRows)
private def box17503_13_gram841_run0 : Option (Grid 11) := box17503_13_gram841_run0Rows.map Grid.ofRows
private theorem box17503_13_gram841_run0_eq : (box17503_13_gram840_left.bind (run row17503Orientation.signs 6 0xa981904191a4a98140818031)) = box17503_13_gram841_run0 := by decide +kernel

private theorem box17503_13_gram841_run : box17503_13_gram840_left.bind (run row17503Orientation.signs 6 0xa981904191a4a98140818031) = box17503_13_gram841_run0 :=
  box17503_13_gram841_run0_eq

private def box17503_13_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram841_run0 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram841_left : Option (Grid 11) := box17503_13_gram841_leftRows.map Grid.ofRows
private theorem box17503_13_gram841_left_eq : splitChild? row17503Orientation.signs box17503_13_gram841_run0 0 0 1 10 (187858038704699) false = box17503_13_gram841_left := by decide +kernel

private def box17503_13_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram841_run0 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram841_right : Option (Grid 11) := box17503_13_gram841_rightRows.map Grid.ofRows
private theorem box17503_13_gram841_right_eq : splitChild? row17503Orientation.signs box17503_13_gram841_run0 0 0 1 10 (187858038704699) true = box17503_13_gram841_right := by decide +kernel

private def box17503_13_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram841_left.bind (run row17503Orientation.signs 8 0x8410409890a2905292a0a940905292a1408184a091a292a19081408121a0a28591a482a0a9809580a285908184a082a050a891a4a081))).map Grid.toRows)
private def box17503_13_gram842_run0 : Option (Grid 11) := box17503_13_gram842_run0Rows.map Grid.ofRows
private theorem box17503_13_gram842_run0_eq : (box17503_13_gram841_left.bind (run row17503Orientation.signs 8 0x8410409890a2905292a0a940905292a1408184a091a292a19081408121a0a28591a482a0a9809580a285908184a082a050a891a4a081)) = box17503_13_gram842_run0 := by decide +kernel

private def box17503_13_gram842_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram842_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a0a940905292a1408184a091a292a19081408121a0a28591a482a0a980))).map Grid.toRows)
private def box17503_13_gram842_run8 : Option (Grid 11) := box17503_13_gram842_run8Rows.map Grid.ofRows
private theorem box17503_13_gram842_run8_eq : (box17503_13_gram842_run0.bind (run row17503Orientation.signs 8 0x8410409890a2905292a0a940905292a1408184a091a292a19081408121a0a28591a482a0a980)) = box17503_13_gram842_run8 := by decide +kernel

private def box17503_13_gram842_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram842_run8.bind (run row17503Orientation.signs 8 0x8410409890a2905292a0a940905292a1408184a091a2))).map Grid.toRows)
private def box17503_13_gram842_run16 : Option (Grid 11) := box17503_13_gram842_run16Rows.map Grid.ofRows
private theorem box17503_13_gram842_run16_eq : (box17503_13_gram842_run8.bind (run row17503Orientation.signs 8 0x8410409890a2905292a0a940905292a1408184a091a2)) = box17503_13_gram842_run16 := by decide +kernel

private def box17503_13_gram842_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram842_run16.bind (run row17503Orientation.signs 3 0x8410409890a2))).map Grid.toRows)
private def box17503_13_gram842_run24 : Option (Grid 11) := box17503_13_gram842_run24Rows.map Grid.ofRows
private theorem box17503_13_gram842_run24_eq : (box17503_13_gram842_run16.bind (run row17503Orientation.signs 3 0x8410409890a2)) = box17503_13_gram842_run24 := by decide +kernel

private theorem box17503_13_gram842_run : box17503_13_gram841_left.bind (run row17503Orientation.signs 27 0x8410409890a2905292a0a940905292a1408184a091a292a19081408121a0a28591a482a0a9809580a285908184a082a050a891a4a081) = box17503_13_gram842_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8410409890a2905292a0a940905292a1408184a091a292a19081408121a0a28591a482a0a9809580a285908184a082a050a891a4a081 box17503_13_gram842_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8410409890a2905292a0a940905292a1408184a091a292a19081408121a0a28591a482a0a980 box17503_13_gram842_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8410409890a2905292a0a940905292a1408184a091a2 box17503_13_gram842_run16_eq (box17503_13_gram842_run24_eq)))

def box17503_13_gram842 : Tree 11 := .close 27 0x8410409890a2905292a0a940905292a1408184a091a292a19081408121a0a28591a482a0a9809580a285908184a082a050a891a4a081
private theorem box17503_13_gram842_checked : box17503_13_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram841_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram842_run (by decide +kernel)

private def box17503_13_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram841_right.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a2539381824032404310429643814081927142a021a06480a28591a4978182a08490a98053a8a28560529081408182a050a886a791a487a184a1a381a271a041a031))).map Grid.toRows)
private def box17503_13_gram843_run0 : Option (Grid 11) := box17503_13_gram843_run0Rows.map Grid.ofRows
private theorem box17503_13_gram843_run0_eq : (box17503_13_gram841_right.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a2539381824032404310429643814081927142a021a06480a28591a4978182a08490a98053a8a28560529081408182a050a886a791a487a184a1a381a271a041a031)) = box17503_13_gram843_run0 := by decide +kernel

private def box17503_13_gram843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram843_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a2539381824032404310429643814081927142a021a06480a28591a4978182a08490a98053a8a28560529081408182a050a8))).map Grid.toRows)
private def box17503_13_gram843_run8 : Option (Grid 11) := box17503_13_gram843_run8Rows.map Grid.ofRows
private theorem box17503_13_gram843_run8_eq : (box17503_13_gram843_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a2539381824032404310429643814081927142a021a06480a28591a4978182a08490a98053a8a28560529081408182a050a8)) = box17503_13_gram843_run8 := by decide +kernel

private def box17503_13_gram843_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram843_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a2539381824032404310429643814081927142a021a06480a28591a4978182a08490))).map Grid.toRows)
private def box17503_13_gram843_run16 : Option (Grid 11) := box17503_13_gram843_run16Rows.map Grid.ofRows
private theorem box17503_13_gram843_run16_eq : (box17503_13_gram843_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a2539381824032404310429643814081927142a021a06480a28591a4978182a08490)) = box17503_13_gram843_run16 := by decide +kernel

private def box17503_13_gram843_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram843_run16.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a25393818240324043104296438140819271))).map Grid.toRows)
private def box17503_13_gram843_run24 : Option (Grid 11) := box17503_13_gram843_run24Rows.map Grid.ofRows
private theorem box17503_13_gram843_run24_eq : (box17503_13_gram843_run16.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a25393818240324043104296438140819271)) = box17503_13_gram843_run24 := by decide +kernel

private def box17503_13_gram843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram843_run24.bind (run row17503Orientation.signs 5 0xa2404296a28592a3a253))).map Grid.toRows)
private def box17503_13_gram843_run32 : Option (Grid 11) := box17503_13_gram843_run32Rows.map Grid.ofRows
private theorem box17503_13_gram843_run32_eq : (box17503_13_gram843_run24.bind (run row17503Orientation.signs 5 0xa2404296a28592a3a253)) = box17503_13_gram843_run32 := by decide +kernel

private theorem box17503_13_gram843_run : box17503_13_gram841_right.bind (run row17503Orientation.signs 37 0xa2404296a28592a3a2539381824032404310429643814081927142a021a06480a28591a4978182a08490a98053a8a28560529081408182a050a886a791a487a184a1a381a271a041a031) = box17503_13_gram843_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa2404296a28592a3a2539381824032404310429643814081927142a021a06480a28591a4978182a08490a98053a8a28560529081408182a050a886a791a487a184a1a381a271a041a031 box17503_13_gram843_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa2404296a28592a3a2539381824032404310429643814081927142a021a06480a28591a4978182a08490a98053a8a28560529081408182a050a8 box17503_13_gram843_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa2404296a28592a3a2539381824032404310429643814081927142a021a06480a28591a4978182a08490 box17503_13_gram843_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa2404296a28592a3a25393818240324043104296438140819271 box17503_13_gram843_run24_eq (box17503_13_gram843_run32_eq))))

def box17503_13_gram843 : Tree 11 := .close 37 0xa2404296a28592a3a2539381824032404310429643814081927142a021a06480a28591a4978182a08490a98053a8a28560529081408182a050a886a791a487a184a1a381a271a041a031
private theorem box17503_13_gram843_checked : box17503_13_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram841_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram843_run (by decide +kernel)

def box17503_13_gram841 : Tree 11 := .split 6 0xa981904191a4a98140818031 1 10 (187858038704699) box17503_13_gram842 box17503_13_gram843
private theorem box17503_13_gram841_checked : box17503_13_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram840_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram841_run box17503_13_gram841_left_eq box17503_13_gram841_right_eq box17503_13_gram842_checked box17503_13_gram843_checked

private def box17503_13_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram840_right.bind (run row17503Orientation.signs 8 0xa981904191a891a487a1a98140818031))).map Grid.toRows)
private def box17503_13_gram844_run0 : Option (Grid 11) := box17503_13_gram844_run0Rows.map Grid.ofRows
private theorem box17503_13_gram844_run0_eq : (box17503_13_gram840_right.bind (run row17503Orientation.signs 8 0xa981904191a891a487a1a98140818031)) = box17503_13_gram844_run0 := by decide +kernel

private theorem box17503_13_gram844_run : box17503_13_gram840_right.bind (run row17503Orientation.signs 8 0xa981904191a891a487a1a98140818031) = box17503_13_gram844_run0 :=
  box17503_13_gram844_run0_eq

private def box17503_13_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram844_run0 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram844_left : Option (Grid 11) := box17503_13_gram844_leftRows.map Grid.ofRows
private theorem box17503_13_gram844_left_eq : splitChild? row17503Orientation.signs box17503_13_gram844_run0 0 0 1 10 (187858038704699) false = box17503_13_gram844_left := by decide +kernel

private def box17503_13_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram844_run0 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram844_right : Option (Grid 11) := box17503_13_gram844_rightRows.map Grid.ofRows
private theorem box17503_13_gram844_right_eq : splitChild? row17503Orientation.signs box17503_13_gram844_run0 0 0 1 10 (187858038704699) true = box17503_13_gram844_right := by decide +kernel

private def box17503_13_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram844_left.bind (run row17503Orientation.signs 4 0x91a4a980908191a4))).map Grid.toRows)
private def box17503_13_gram845_run0 : Option (Grid 11) := box17503_13_gram845_run0Rows.map Grid.ofRows
private theorem box17503_13_gram845_run0_eq : (box17503_13_gram844_left.bind (run row17503Orientation.signs 4 0x91a4a980908191a4)) = box17503_13_gram845_run0 := by decide +kernel

private theorem box17503_13_gram845_run : box17503_13_gram844_left.bind (run row17503Orientation.signs 4 0x91a4a980908191a4) = box17503_13_gram845_run0 :=
  box17503_13_gram845_run0_eq

private def box17503_13_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram845_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram845_left : Option (Grid 11) := box17503_13_gram845_leftRows.map Grid.ofRows
private theorem box17503_13_gram845_left_eq : splitChild? row17503Orientation.signs box17503_13_gram845_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram845_left := by decide +kernel

private def box17503_13_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram845_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram845_right : Option (Grid 11) := box17503_13_gram845_rightRows.map Grid.ofRows
private theorem box17503_13_gram845_right_eq : splitChild? row17503Orientation.signs box17503_13_gram845_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram845_right := by decide +kernel

private def box17503_13_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram845_left.bind (run row17503Orientation.signs 8 0x6194648060529081408153a891a850a886a7718387a184a1))).map Grid.toRows)
private def box17503_13_gram846_run0 : Option (Grid 11) := box17503_13_gram846_run0Rows.map Grid.ofRows
private theorem box17503_13_gram846_run0_eq : (box17503_13_gram845_left.bind (run row17503Orientation.signs 8 0x6194648060529081408153a891a850a886a7718387a184a1)) = box17503_13_gram846_run0 := by decide +kernel

private def box17503_13_gram846_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram846_run0.bind (run row17503Orientation.signs 4 0x6194648060529081))).map Grid.toRows)
private def box17503_13_gram846_run8 : Option (Grid 11) := box17503_13_gram846_run8Rows.map Grid.ofRows
private theorem box17503_13_gram846_run8_eq : (box17503_13_gram846_run0.bind (run row17503Orientation.signs 4 0x6194648060529081)) = box17503_13_gram846_run8 := by decide +kernel

private theorem box17503_13_gram846_run : box17503_13_gram845_left.bind (run row17503Orientation.signs 12 0x6194648060529081408153a891a850a886a7718387a184a1) = box17503_13_gram846_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x6194648060529081408153a891a850a886a7718387a184a1 box17503_13_gram846_run0_eq (box17503_13_gram846_run8_eq)

private def box17503_13_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram846_run8 0 0 1 8 (92036397290824) false).map Grid.toRows)
private def box17503_13_gram846_left : Option (Grid 11) := box17503_13_gram846_leftRows.map Grid.ofRows
private theorem box17503_13_gram846_left_eq : splitChild? row17503Orientation.signs box17503_13_gram846_run8 0 0 1 8 (92036397290824) false = box17503_13_gram846_left := by decide +kernel

private def box17503_13_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram846_run8 0 0 1 8 (92036397290824) true).map Grid.toRows)
private def box17503_13_gram846_right : Option (Grid 11) := box17503_13_gram846_rightRows.map Grid.ofRows
private theorem box17503_13_gram846_right_eq : splitChild? row17503Orientation.signs box17503_13_gram846_run8 0 0 1 8 (92036397290824) true = box17503_13_gram846_right := by decide +kernel

private def box17503_13_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram846_left.bind (run row17503Orientation.signs 8 0x90626052908192719761618021506130652051a850a8519891a4608495a384a1a9819781a3819381a0814081867180318490))).map Grid.toRows)
private def box17503_13_gram847_run0 : Option (Grid 11) := box17503_13_gram847_run0Rows.map Grid.ofRows
private theorem box17503_13_gram847_run0_eq : (box17503_13_gram846_left.bind (run row17503Orientation.signs 8 0x90626052908192719761618021506130652051a850a8519891a4608495a384a1a9819781a3819381a0814081867180318490)) = box17503_13_gram847_run0 := by decide +kernel

private def box17503_13_gram847_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram847_run0.bind (run row17503Orientation.signs 8 0x90626052908192719761618021506130652051a850a8519891a4608495a384a1a981))).map Grid.toRows)
private def box17503_13_gram847_run8 : Option (Grid 11) := box17503_13_gram847_run8Rows.map Grid.ofRows
private theorem box17503_13_gram847_run8_eq : (box17503_13_gram847_run0.bind (run row17503Orientation.signs 8 0x90626052908192719761618021506130652051a850a8519891a4608495a384a1a981)) = box17503_13_gram847_run8 := by decide +kernel

private def box17503_13_gram847_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram847_run8.bind (run row17503Orientation.signs 8 0x906260529081927197616180215061306520))).map Grid.toRows)
private def box17503_13_gram847_run16 : Option (Grid 11) := box17503_13_gram847_run16Rows.map Grid.ofRows
private theorem box17503_13_gram847_run16_eq : (box17503_13_gram847_run8.bind (run row17503Orientation.signs 8 0x906260529081927197616180215061306520)) = box17503_13_gram847_run16 := by decide +kernel

private def box17503_13_gram847_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram847_run16.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_13_gram847_run24 : Option (Grid 11) := box17503_13_gram847_run24Rows.map Grid.ofRows
private theorem box17503_13_gram847_run24_eq : (box17503_13_gram847_run16.bind (run row17503Orientation.signs 1 0x9062)) = box17503_13_gram847_run24 := by decide +kernel

private theorem box17503_13_gram847_run : box17503_13_gram846_left.bind (run row17503Orientation.signs 25 0x90626052908192719761618021506130652051a850a8519891a4608495a384a1a9819781a3819381a0814081867180318490) = box17503_13_gram847_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90626052908192719761618021506130652051a850a8519891a4608495a384a1a9819781a3819381a0814081867180318490 box17503_13_gram847_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90626052908192719761618021506130652051a850a8519891a4608495a384a1a981 box17503_13_gram847_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x906260529081927197616180215061306520 box17503_13_gram847_run16_eq (box17503_13_gram847_run24_eq)))

def box17503_13_gram847 : Tree 11 := .close 25 0x90626052908192719761618021506130652051a850a8519891a4608495a384a1a9819781a3819381a0814081867180318490
private theorem box17503_13_gram847_checked : box17503_13_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram846_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram847_run (by decide +kernel)

private def box17503_13_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram846_right.bind (run row17503Orientation.signs 8 0x906260529081608192719761618021506520612050a8519886a791a4608495a3718387a184a1a9819781a3819381a0814081867180318490))).map Grid.toRows)
private def box17503_13_gram848_run0 : Option (Grid 11) := box17503_13_gram848_run0Rows.map Grid.ofRows
private theorem box17503_13_gram848_run0_eq : (box17503_13_gram846_right.bind (run row17503Orientation.signs 8 0x906260529081608192719761618021506520612050a8519886a791a4608495a3718387a184a1a9819781a3819381a0814081867180318490)) = box17503_13_gram848_run0 := by decide +kernel

private def box17503_13_gram848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram848_run0.bind (run row17503Orientation.signs 8 0x906260529081608192719761618021506520612050a8519886a791a4608495a3718387a184a1a981))).map Grid.toRows)
private def box17503_13_gram848_run8 : Option (Grid 11) := box17503_13_gram848_run8Rows.map Grid.ofRows
private theorem box17503_13_gram848_run8_eq : (box17503_13_gram848_run0.bind (run row17503Orientation.signs 8 0x906260529081608192719761618021506520612050a8519886a791a4608495a3718387a184a1a981)) = box17503_13_gram848_run8 := by decide +kernel

private def box17503_13_gram848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram848_run8.bind (run row17503Orientation.signs 8 0x906260529081608192719761618021506520612050a85198))).map Grid.toRows)
private def box17503_13_gram848_run16 : Option (Grid 11) := box17503_13_gram848_run16Rows.map Grid.ofRows
private theorem box17503_13_gram848_run16_eq : (box17503_13_gram848_run8.bind (run row17503Orientation.signs 8 0x906260529081608192719761618021506520612050a85198)) = box17503_13_gram848_run16 := by decide +kernel

private def box17503_13_gram848_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram848_run16.bind (run row17503Orientation.signs 4 0x9062605290816081))).map Grid.toRows)
private def box17503_13_gram848_run24 : Option (Grid 11) := box17503_13_gram848_run24Rows.map Grid.ofRows
private theorem box17503_13_gram848_run24_eq : (box17503_13_gram848_run16.bind (run row17503Orientation.signs 4 0x9062605290816081)) = box17503_13_gram848_run24 := by decide +kernel

private theorem box17503_13_gram848_run : box17503_13_gram846_right.bind (run row17503Orientation.signs 28 0x906260529081608192719761618021506520612050a8519886a791a4608495a3718387a184a1a9819781a3819381a0814081867180318490) = box17503_13_gram848_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x906260529081608192719761618021506520612050a8519886a791a4608495a3718387a184a1a9819781a3819381a0814081867180318490 box17503_13_gram848_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x906260529081608192719761618021506520612050a8519886a791a4608495a3718387a184a1a981 box17503_13_gram848_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x906260529081608192719761618021506520612050a85198 box17503_13_gram848_run16_eq (box17503_13_gram848_run24_eq)))

def box17503_13_gram848 : Tree 11 := .close 28 0x906260529081608192719761618021506520612050a8519886a791a4608495a3718387a184a1a9819781a3819381a0814081867180318490
private theorem box17503_13_gram848_checked : box17503_13_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram846_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram848_run (by decide +kernel)

def box17503_13_gram846 : Tree 11 := .split 12 0x6194648060529081408153a891a850a886a7718387a184a1 1 8 (92036397290824) box17503_13_gram847 box17503_13_gram848
private theorem box17503_13_gram846_checked : box17503_13_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram845_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram846_run box17503_13_gram846_left_eq box17503_13_gram846_right_eq box17503_13_gram847_checked box17503_13_gram848_checked

private def box17503_13_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram845_right.bind (run row17503Orientation.signs 5 0x605250a886a784a1a081))).map Grid.toRows)
private def box17503_13_gram849_run0 : Option (Grid 11) := box17503_13_gram849_run0Rows.map Grid.ofRows
private theorem box17503_13_gram849_run0_eq : (box17503_13_gram845_right.bind (run row17503Orientation.signs 5 0x605250a886a784a1a081)) = box17503_13_gram849_run0 := by decide +kernel

private theorem box17503_13_gram849_run : box17503_13_gram845_right.bind (run row17503Orientation.signs 5 0x605250a886a784a1a081) = box17503_13_gram849_run0 :=
  box17503_13_gram849_run0_eq

private def box17503_13_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram849_run0 0 0 1 8 (92036397290824) false).map Grid.toRows)
private def box17503_13_gram849_left : Option (Grid 11) := box17503_13_gram849_leftRows.map Grid.ofRows
private theorem box17503_13_gram849_left_eq : splitChild? row17503Orientation.signs box17503_13_gram849_run0 0 0 1 8 (92036397290824) false = box17503_13_gram849_left := by decide +kernel

private def box17503_13_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram849_run0 0 0 1 8 (92036397290824) true).map Grid.toRows)
private def box17503_13_gram849_right : Option (Grid 11) := box17503_13_gram849_rightRows.map Grid.ofRows
private theorem box17503_13_gram849_right_eq : splitChild? row17503Orientation.signs box17503_13_gram849_run0 0 0 1 8 (92036397290824) true = box17503_13_gram849_right := by decide +kernel

private def box17503_13_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram849_left.bind (run row17503Orientation.signs 8 0x5420429654a392a3a2534381408142a032a0a9806480a25053a850a884a1a3819381a081908140818031))).map Grid.toRows)
private def box17503_13_gram850_run0 : Option (Grid 11) := box17503_13_gram850_run0Rows.map Grid.ofRows
private theorem box17503_13_gram850_run0_eq : (box17503_13_gram849_left.bind (run row17503Orientation.signs 8 0x5420429654a392a3a2534381408142a032a0a9806480a25053a850a884a1a3819381a081908140818031)) = box17503_13_gram850_run0 := by decide +kernel

private def box17503_13_gram850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram850_run0.bind (run row17503Orientation.signs 8 0x5420429654a392a3a2534381408142a032a0a9806480a25053a8))).map Grid.toRows)
private def box17503_13_gram850_run8 : Option (Grid 11) := box17503_13_gram850_run8Rows.map Grid.ofRows
private theorem box17503_13_gram850_run8_eq : (box17503_13_gram850_run0.bind (run row17503Orientation.signs 8 0x5420429654a392a3a2534381408142a032a0a9806480a25053a8)) = box17503_13_gram850_run8 := by decide +kernel

private def box17503_13_gram850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram850_run8.bind (run row17503Orientation.signs 5 0x5420429654a392a3a253))).map Grid.toRows)
private def box17503_13_gram850_run16 : Option (Grid 11) := box17503_13_gram850_run16Rows.map Grid.ofRows
private theorem box17503_13_gram850_run16_eq : (box17503_13_gram850_run8.bind (run row17503Orientation.signs 5 0x5420429654a392a3a253)) = box17503_13_gram850_run16 := by decide +kernel

private theorem box17503_13_gram850_run : box17503_13_gram849_left.bind (run row17503Orientation.signs 21 0x5420429654a392a3a2534381408142a032a0a9806480a25053a850a884a1a3819381a081908140818031) = box17503_13_gram850_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x5420429654a392a3a2534381408142a032a0a9806480a25053a850a884a1a3819381a081908140818031 box17503_13_gram850_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x5420429654a392a3a2534381408142a032a0a9806480a25053a8 box17503_13_gram850_run8_eq (box17503_13_gram850_run16_eq))

def box17503_13_gram850 : Tree 11 := .close 21 0x5420429654a392a3a2534381408142a032a0a9806480a25053a850a884a1a3819381a081908140818031
private theorem box17503_13_gram850_checked : box17503_13_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram849_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram850_run (by decide +kernel)

private def box17503_13_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram849_right.bind (run row17503Orientation.signs 8 0x90525042908192719761726121a06180a24095a84296a285928591a46194608495a354a3a9436052978193814381408182a06480a2506520612053a891a850a886a791a46084718387a184a1a981a381a08140818031))).map Grid.toRows)
private def box17503_13_gram851_run0 : Option (Grid 11) := box17503_13_gram851_run0Rows.map Grid.ofRows
private theorem box17503_13_gram851_run0_eq : (box17503_13_gram849_right.bind (run row17503Orientation.signs 8 0x90525042908192719761726121a06180a24095a84296a285928591a46194608495a354a3a9436052978193814381408182a06480a2506520612053a891a850a886a791a46084718387a184a1a981a381a08140818031)) = box17503_13_gram851_run0 := by decide +kernel

private def box17503_13_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram851_run0.bind (run row17503Orientation.signs 8 0x90525042908192719761726121a06180a24095a84296a285928591a46194608495a354a3a9436052978193814381408182a06480a2506520612053a891a850a886a791a46084))).map Grid.toRows)
private def box17503_13_gram851_run8 : Option (Grid 11) := box17503_13_gram851_run8Rows.map Grid.ofRows
private theorem box17503_13_gram851_run8_eq : (box17503_13_gram851_run0.bind (run row17503Orientation.signs 8 0x90525042908192719761726121a06180a24095a84296a285928591a46194608495a354a3a9436052978193814381408182a06480a2506520612053a891a850a886a791a46084)) = box17503_13_gram851_run8 := by decide +kernel

private def box17503_13_gram851_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram851_run8.bind (run row17503Orientation.signs 8 0x90525042908192719761726121a06180a24095a84296a285928591a46194608495a354a3a9436052978193814381408182a06480a250))).map Grid.toRows)
private def box17503_13_gram851_run16 : Option (Grid 11) := box17503_13_gram851_run16Rows.map Grid.ofRows
private theorem box17503_13_gram851_run16_eq : (box17503_13_gram851_run8.bind (run row17503Orientation.signs 8 0x90525042908192719761726121a06180a24095a84296a285928591a46194608495a354a3a9436052978193814381408182a06480a250)) = box17503_13_gram851_run16 := by decide +kernel

private def box17503_13_gram851_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram851_run16.bind (run row17503Orientation.signs 8 0x90525042908192719761726121a06180a24095a84296a285928591a46194608495a354a3a943))).map Grid.toRows)
private def box17503_13_gram851_run24 : Option (Grid 11) := box17503_13_gram851_run24Rows.map Grid.ofRows
private theorem box17503_13_gram851_run24_eq : (box17503_13_gram851_run16.bind (run row17503Orientation.signs 8 0x90525042908192719761726121a06180a24095a84296a285928591a46194608495a354a3a943)) = box17503_13_gram851_run24 := by decide +kernel

private def box17503_13_gram851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram851_run24.bind (run row17503Orientation.signs 8 0x90525042908192719761726121a06180a24095a84296))).map Grid.toRows)
private def box17503_13_gram851_run32 : Option (Grid 11) := box17503_13_gram851_run32Rows.map Grid.ofRows
private theorem box17503_13_gram851_run32_eq : (box17503_13_gram851_run24.bind (run row17503Orientation.signs 8 0x90525042908192719761726121a06180a24095a84296)) = box17503_13_gram851_run32 := by decide +kernel

private def box17503_13_gram851_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram851_run32.bind (run row17503Orientation.signs 3 0x905250429081))).map Grid.toRows)
private def box17503_13_gram851_run40 : Option (Grid 11) := box17503_13_gram851_run40Rows.map Grid.ofRows
private theorem box17503_13_gram851_run40_eq : (box17503_13_gram851_run32.bind (run row17503Orientation.signs 3 0x905250429081)) = box17503_13_gram851_run40 := by decide +kernel

private theorem box17503_13_gram851_run : box17503_13_gram849_right.bind (run row17503Orientation.signs 43 0x90525042908192719761726121a06180a24095a84296a285928591a46194608495a354a3a9436052978193814381408182a06480a2506520612053a891a850a886a791a46084718387a184a1a981a381a08140818031) = box17503_13_gram851_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x90525042908192719761726121a06180a24095a84296a285928591a46194608495a354a3a9436052978193814381408182a06480a2506520612053a891a850a886a791a46084718387a184a1a981a381a08140818031 box17503_13_gram851_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x90525042908192719761726121a06180a24095a84296a285928591a46194608495a354a3a9436052978193814381408182a06480a2506520612053a891a850a886a791a46084 box17503_13_gram851_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x90525042908192719761726121a06180a24095a84296a285928591a46194608495a354a3a9436052978193814381408182a06480a250 box17503_13_gram851_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x90525042908192719761726121a06180a24095a84296a285928591a46194608495a354a3a943 box17503_13_gram851_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x90525042908192719761726121a06180a24095a84296 box17503_13_gram851_run32_eq (box17503_13_gram851_run40_eq)))))

def box17503_13_gram851 : Tree 11 := .close 43 0x90525042908192719761726121a06180a24095a84296a285928591a46194608495a354a3a9436052978193814381408182a06480a2506520612053a891a850a886a791a46084718387a184a1a981a381a08140818031
private theorem box17503_13_gram851_checked : box17503_13_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram849_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram851_run (by decide +kernel)

def box17503_13_gram849 : Tree 11 := .split 5 0x605250a886a784a1a081 1 8 (92036397290824) box17503_13_gram850 box17503_13_gram851
private theorem box17503_13_gram849_checked : box17503_13_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram845_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram849_run box17503_13_gram849_left_eq box17503_13_gram849_right_eq box17503_13_gram850_checked box17503_13_gram851_checked

def box17503_13_gram845 : Tree 11 := .split 4 0x91a4a980908191a4 8 10 (-113591201807177) box17503_13_gram846 box17503_13_gram849
private theorem box17503_13_gram845_checked : box17503_13_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram844_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram845_run box17503_13_gram845_left_eq box17503_13_gram845_right_eq box17503_13_gram846_checked box17503_13_gram849_checked

private def box17503_13_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram844_right.bind (run row17503Orientation.signs 8 0x906290819271726121a0a2404296a28591a4619460949062a981908160819271976182a061806120a28591a4619460846052a98182a0648091a850a886a791a4718387a184a140a1a981a041a031))).map Grid.toRows)
private def box17503_13_gram852_run0 : Option (Grid 11) := box17503_13_gram852_run0Rows.map Grid.ofRows
private theorem box17503_13_gram852_run0_eq : (box17503_13_gram844_right.bind (run row17503Orientation.signs 8 0x906290819271726121a0a2404296a28591a4619460949062a981908160819271976182a061806120a28591a4619460846052a98182a0648091a850a886a791a4718387a184a140a1a981a041a031)) = box17503_13_gram852_run0 := by decide +kernel

private def box17503_13_gram852_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram852_run0.bind (run row17503Orientation.signs 8 0x906290819271726121a0a2404296a28591a4619460949062a981908160819271976182a061806120a28591a4619460846052a98182a0648091a850a886a7))).map Grid.toRows)
private def box17503_13_gram852_run8 : Option (Grid 11) := box17503_13_gram852_run8Rows.map Grid.ofRows
private theorem box17503_13_gram852_run8_eq : (box17503_13_gram852_run0.bind (run row17503Orientation.signs 8 0x906290819271726121a0a2404296a28591a4619460949062a981908160819271976182a061806120a28591a4619460846052a98182a0648091a850a886a7)) = box17503_13_gram852_run8 := by decide +kernel

private def box17503_13_gram852_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram852_run8.bind (run row17503Orientation.signs 8 0x906290819271726121a0a2404296a28591a4619460949062a981908160819271976182a061806120a28591a46194))).map Grid.toRows)
private def box17503_13_gram852_run16 : Option (Grid 11) := box17503_13_gram852_run16Rows.map Grid.ofRows
private theorem box17503_13_gram852_run16_eq : (box17503_13_gram852_run8.bind (run row17503Orientation.signs 8 0x906290819271726121a0a2404296a28591a4619460949062a981908160819271976182a061806120a28591a46194)) = box17503_13_gram852_run16 := by decide +kernel

private def box17503_13_gram852_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram852_run16.bind (run row17503Orientation.signs 8 0x906290819271726121a0a2404296a28591a4619460949062a98190816081))).map Grid.toRows)
private def box17503_13_gram852_run24 : Option (Grid 11) := box17503_13_gram852_run24Rows.map Grid.ofRows
private theorem box17503_13_gram852_run24_eq : (box17503_13_gram852_run16.bind (run row17503Orientation.signs 8 0x906290819271726121a0a2404296a28591a4619460949062a98190816081)) = box17503_13_gram852_run24 := by decide +kernel

private def box17503_13_gram852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram852_run24.bind (run row17503Orientation.signs 7 0x906290819271726121a0a2404296))).map Grid.toRows)
private def box17503_13_gram852_run32 : Option (Grid 11) := box17503_13_gram852_run32Rows.map Grid.ofRows
private theorem box17503_13_gram852_run32_eq : (box17503_13_gram852_run24.bind (run row17503Orientation.signs 7 0x906290819271726121a0a2404296)) = box17503_13_gram852_run32 := by decide +kernel

private theorem box17503_13_gram852_run : box17503_13_gram844_right.bind (run row17503Orientation.signs 39 0x906290819271726121a0a2404296a28591a4619460949062a981908160819271976182a061806120a28591a4619460846052a98182a0648091a850a886a791a4718387a184a140a1a981a041a031) = box17503_13_gram852_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x906290819271726121a0a2404296a28591a4619460949062a981908160819271976182a061806120a28591a4619460846052a98182a0648091a850a886a791a4718387a184a140a1a981a041a031 box17503_13_gram852_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x906290819271726121a0a2404296a28591a4619460949062a981908160819271976182a061806120a28591a4619460846052a98182a0648091a850a886a7 box17503_13_gram852_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x906290819271726121a0a2404296a28591a4619460949062a981908160819271976182a061806120a28591a46194 box17503_13_gram852_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x906290819271726121a0a2404296a28591a4619460949062a98190816081 box17503_13_gram852_run24_eq (box17503_13_gram852_run32_eq))))

def box17503_13_gram852 : Tree 11 := .close 39 0x906290819271726121a0a2404296a28591a4619460949062a981908160819271976182a061806120a28591a4619460846052a98182a0648091a850a886a791a4718387a184a140a1a981a041a031
private theorem box17503_13_gram852_checked : box17503_13_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram844_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram852_run (by decide +kernel)

def box17503_13_gram844 : Tree 11 := .split 8 0xa981904191a891a487a1a98140818031 1 10 (187858038704699) box17503_13_gram845 box17503_13_gram852
private theorem box17503_13_gram844_checked : box17503_13_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram840_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram844_run box17503_13_gram844_left_eq box17503_13_gram844_right_eq box17503_13_gram845_checked box17503_13_gram852_checked

def box17503_13_gram840 : Tree 11 := .split 4 0x91a4a98191a4a981 1 8 (80014236450439) box17503_13_gram841 box17503_13_gram844
private theorem box17503_13_gram840_checked : box17503_13_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram834_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram840_run box17503_13_gram840_left_eq box17503_13_gram840_right_eq box17503_13_gram841_checked box17503_13_gram844_checked

def box17503_13_gram834 : Tree 11 := .split 3 0xa341a041a031 8 10 (-125969007956764) box17503_13_gram835 box17503_13_gram840
theorem box17503_13_gram834_checked : box17503_13_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram800_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram834_run box17503_13_gram834_left_eq box17503_13_gram834_right_eq box17503_13_gram835_checked box17503_13_gram840_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
