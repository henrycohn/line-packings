module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram62_right.bind (run row36647Orientation.signs 2 0x21656154))).map Grid.toRows)
private def box36647_13_gram78_run0 : Option (Grid 11) := box36647_13_gram78_run0Rows.map Grid.ofRows
private theorem box36647_13_gram78_run0_eq : (box36647_13_gram62_right.bind (run row36647Orientation.signs 2 0x21656154)) = box36647_13_gram78_run0 := by decide +kernel

private theorem box36647_13_gram78_run : box36647_13_gram62_right.bind (run row36647Orientation.signs 2 0x21656154) = box36647_13_gram78_run0 :=
  box36647_13_gram78_run0_eq

private def box36647_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram78_run0 0 0 4 5 (39324364909651) false).map Grid.toRows)
private def box36647_13_gram78_left : Option (Grid 11) := box36647_13_gram78_leftRows.map Grid.ofRows
private theorem box36647_13_gram78_left_eq : splitChild? row36647Orientation.signs box36647_13_gram78_run0 0 0 4 5 (39324364909651) false = box36647_13_gram78_left := by decide +kernel

private def box36647_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram78_run0 0 0 4 5 (39324364909651) true).map Grid.toRows)
private def box36647_13_gram78_right : Option (Grid 11) := box36647_13_gram78_rightRows.map Grid.ofRows
private theorem box36647_13_gram78_right_eq : splitChild? row36647Orientation.signs box36647_13_gram78_run0 0 0 4 5 (39324364909651) true = box36647_13_gram78_right := by decide +kernel

private def box36647_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram78_left.bind (run row36647Orientation.signs 3 0x43a8a4654251))).map Grid.toRows)
private def box36647_13_gram79_run0 : Option (Grid 11) := box36647_13_gram79_run0Rows.map Grid.ofRows
private theorem box36647_13_gram79_run0_eq : (box36647_13_gram78_left.bind (run row36647Orientation.signs 3 0x43a8a4654251)) = box36647_13_gram79_run0 := by decide +kernel

private theorem box36647_13_gram79_run : box36647_13_gram78_left.bind (run row36647Orientation.signs 3 0x43a8a4654251) = box36647_13_gram79_run0 :=
  box36647_13_gram79_run0_eq

private def box36647_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram79_run0 0 0 5 6 (88835589508000) false).map Grid.toRows)
private def box36647_13_gram79_left : Option (Grid 11) := box36647_13_gram79_leftRows.map Grid.ofRows
private theorem box36647_13_gram79_left_eq : splitChild? row36647Orientation.signs box36647_13_gram79_run0 0 0 5 6 (88835589508000) false = box36647_13_gram79_left := by decide +kernel

private def box36647_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram79_run0 0 0 5 6 (88835589508000) true).map Grid.toRows)
private def box36647_13_gram79_right : Option (Grid 11) := box36647_13_gram79_rightRows.map Grid.ofRows
private theorem box36647_13_gram79_right_eq : splitChild? row36647Orientation.signs box36647_13_gram79_run0 0 0 5 6 (88835589508000) true = box36647_13_gram79_right := by decide +kernel

private def box36647_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram79_left.bind (run row36647Orientation.signs 7 0x85a6865485a686a4a465a2656152))).map Grid.toRows)
private def box36647_13_gram80_run0 : Option (Grid 11) := box36647_13_gram80_run0Rows.map Grid.ofRows
private theorem box36647_13_gram80_run0_eq : (box36647_13_gram79_left.bind (run row36647Orientation.signs 7 0x85a6865485a686a4a465a2656152)) = box36647_13_gram80_run0 := by decide +kernel

private theorem box36647_13_gram80_run : box36647_13_gram79_left.bind (run row36647Orientation.signs 7 0x85a6865485a686a4a465a2656152) = box36647_13_gram80_run0 :=
  box36647_13_gram80_run0_eq

private def box36647_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram80_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram80_left : Option (Grid 11) := box36647_13_gram80_leftRows.map Grid.ofRows
private theorem box36647_13_gram80_left_eq : splitChild? row36647Orientation.signs box36647_13_gram80_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram80_left := by decide +kernel

private def box36647_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram80_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram80_right : Option (Grid 11) := box36647_13_gram80_rightRows.map Grid.ofRows
private theorem box36647_13_gram80_right_eq : splitChild? row36647Orientation.signs box36647_13_gram80_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram80_right := by decide +kernel

private def box36647_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram80_left.bind (run row36647Orientation.signs 8 0x72312130712031203210725432547154315470837492438243728742804132703120539782a681658654725470838792749293828041327085a682a68165986486549254725470424051502185a642a67495a465426521658694956486546154))).map Grid.toRows)
private def box36647_13_gram81_run0 : Option (Grid 11) := box36647_13_gram81_run0Rows.map Grid.ofRows
private theorem box36647_13_gram81_run0_eq : (box36647_13_gram80_left.bind (run row36647Orientation.signs 8 0x72312130712031203210725432547154315470837492438243728742804132703120539782a681658654725470838792749293828041327085a682a68165986486549254725470424051502185a642a67495a465426521658694956486546154)) = box36647_13_gram81_run0 := by decide +kernel

private def box36647_13_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram81_run0.bind (run row36647Orientation.signs 8 0x72312130712031203210725432547154315470837492438243728742804132703120539782a681658654725470838792749293828041327085a682a68165986486549254725470424051502185a642a6))).map Grid.toRows)
private def box36647_13_gram81_run8 : Option (Grid 11) := box36647_13_gram81_run8Rows.map Grid.ofRows
private theorem box36647_13_gram81_run8_eq : (box36647_13_gram81_run0.bind (run row36647Orientation.signs 8 0x72312130712031203210725432547154315470837492438243728742804132703120539782a681658654725470838792749293828041327085a682a68165986486549254725470424051502185a642a6)) = box36647_13_gram81_run8 := by decide +kernel

private def box36647_13_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram81_run8.bind (run row36647Orientation.signs 8 0x72312130712031203210725432547154315470837492438243728742804132703120539782a681658654725470838792749293828041327085a682a681659864))).map Grid.toRows)
private def box36647_13_gram81_run16 : Option (Grid 11) := box36647_13_gram81_run16Rows.map Grid.ofRows
private theorem box36647_13_gram81_run16_eq : (box36647_13_gram81_run8.bind (run row36647Orientation.signs 8 0x72312130712031203210725432547154315470837492438243728742804132703120539782a681658654725470838792749293828041327085a682a681659864)) = box36647_13_gram81_run16 := by decide +kernel

private def box36647_13_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram81_run16.bind (run row36647Orientation.signs 8 0x72312130712031203210725432547154315470837492438243728742804132703120539782a681658654725470838792))).map Grid.toRows)
private def box36647_13_gram81_run24 : Option (Grid 11) := box36647_13_gram81_run24Rows.map Grid.ofRows
private theorem box36647_13_gram81_run24_eq : (box36647_13_gram81_run16.bind (run row36647Orientation.signs 8 0x72312130712031203210725432547154315470837492438243728742804132703120539782a681658654725470838792)) = box36647_13_gram81_run24 := by decide +kernel

private def box36647_13_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram81_run24.bind (run row36647Orientation.signs 8 0x7231213071203120321072543254715431547083749243824372874280413270))).map Grid.toRows)
private def box36647_13_gram81_run32 : Option (Grid 11) := box36647_13_gram81_run32Rows.map Grid.ofRows
private theorem box36647_13_gram81_run32_eq : (box36647_13_gram81_run24.bind (run row36647Orientation.signs 8 0x7231213071203120321072543254715431547083749243824372874280413270)) = box36647_13_gram81_run32 := by decide +kernel

private def box36647_13_gram81_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram81_run32.bind (run row36647Orientation.signs 8 0x72312130712031203210725432547154))).map Grid.toRows)
private def box36647_13_gram81_run40 : Option (Grid 11) := box36647_13_gram81_run40Rows.map Grid.ofRows
private theorem box36647_13_gram81_run40_eq : (box36647_13_gram81_run32.bind (run row36647Orientation.signs 8 0x72312130712031203210725432547154)) = box36647_13_gram81_run40 := by decide +kernel

private theorem box36647_13_gram81_run : box36647_13_gram80_left.bind (run row36647Orientation.signs 48 0x72312130712031203210725432547154315470837492438243728742804132703120539782a681658654725470838792749293828041327085a682a68165986486549254725470424051502185a642a67495a465426521658694956486546154) = box36647_13_gram81_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x72312130712031203210725432547154315470837492438243728742804132703120539782a681658654725470838792749293828041327085a682a68165986486549254725470424051502185a642a67495a465426521658694956486546154 box36647_13_gram81_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x72312130712031203210725432547154315470837492438243728742804132703120539782a681658654725470838792749293828041327085a682a68165986486549254725470424051502185a642a6 box36647_13_gram81_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x72312130712031203210725432547154315470837492438243728742804132703120539782a681658654725470838792749293828041327085a682a681659864 box36647_13_gram81_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x72312130712031203210725432547154315470837492438243728742804132703120539782a681658654725470838792 box36647_13_gram81_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x7231213071203120321072543254715431547083749243824372874280413270 box36647_13_gram81_run32_eq (box36647_13_gram81_run40_eq)))))

def box36647_13_gram81 : Tree 11 := .close 48 0x72312130712031203210725432547154315470837492438243728742804132703120539782a681658654725470838792749293828041327085a682a68165986486549254725470424051502185a642a67495a465426521658694956486546154
private theorem box36647_13_gram81_checked : box36647_13_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram80_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram81_run (by decide +kernel)

private def box36647_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram80_right.bind (run row36647Orientation.signs 8 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a38432848654725470838273749243728742327085a682a68065865472547083749260528742506185a682a6806586549254725460525061502185a642a67495a465426521659564856486546154))).map Grid.toRows)
private def box36647_13_gram82_run0 : Option (Grid 11) := box36647_13_gram82_run0Rows.map Grid.ofRows
private theorem box36647_13_gram82_run0_eq : (box36647_13_gram80_right.bind (run row36647Orientation.signs 8 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a38432848654725470838273749243728742327085a682a68065865472547083749260528742506185a682a6806586549254725460525061502185a642a67495a465426521659564856486546154)) = box36647_13_gram82_run0 := by decide +kernel

private def box36647_13_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram82_run0.bind (run row36647Orientation.signs 8 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a38432848654725470838273749243728742327085a682a68065865472547083749260528742506185a682a6806586549254725460525061502185a642a6))).map Grid.toRows)
private def box36647_13_gram82_run8 : Option (Grid 11) := box36647_13_gram82_run8Rows.map Grid.ofRows
private theorem box36647_13_gram82_run8_eq : (box36647_13_gram82_run0.bind (run row36647Orientation.signs 8 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a38432848654725470838273749243728742327085a682a68065865472547083749260528742506185a682a6806586549254725460525061502185a642a6)) = box36647_13_gram82_run8 := by decide +kernel

private def box36647_13_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram82_run8.bind (run row36647Orientation.signs 8 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a38432848654725470838273749243728742327085a682a68065865472547083749260528742506185a682a68065))).map Grid.toRows)
private def box36647_13_gram82_run16 : Option (Grid 11) := box36647_13_gram82_run16Rows.map Grid.ofRows
private theorem box36647_13_gram82_run16_eq : (box36647_13_gram82_run8.bind (run row36647Orientation.signs 8 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a38432848654725470838273749243728742327085a682a68065865472547083749260528742506185a682a68065)) = box36647_13_gram82_run16 := by decide +kernel

private def box36647_13_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram82_run16.bind (run row36647Orientation.signs 8 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a38432848654725470838273749243728742327085a682a6806586547254))).map Grid.toRows)
private def box36647_13_gram82_run24 : Option (Grid 11) := box36647_13_gram82_run24Rows.map Grid.ofRows
private theorem box36647_13_gram82_run24_eq : (box36647_13_gram82_run16.bind (run row36647Orientation.signs 8 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a38432848654725470838273749243728742327085a682a6806586547254)) = box36647_13_gram82_run24 := by decide +kernel

private def box36647_13_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram82_run24.bind (run row36647Orientation.signs 8 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a384328486547254708382737492))).map Grid.toRows)
private def box36647_13_gram82_run32 : Option (Grid 11) := box36647_13_gram82_run32Rows.map Grid.ofRows
private theorem box36647_13_gram82_run32_eq : (box36647_13_gram82_run24.bind (run row36647Orientation.signs 8 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a384328486547254708382737492)) = box36647_13_gram82_run32 := by decide +kernel

private def box36647_13_gram82_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram82_run32.bind (run row36647Orientation.signs 8 0x321032a53175a38453747154749243824372534132707120312043a85397))).map Grid.toRows)
private def box36647_13_gram82_run40 : Option (Grid 11) := box36647_13_gram82_run40Rows.map Grid.ofRows
private theorem box36647_13_gram82_run40_eq : (box36647_13_gram82_run32.bind (run row36647Orientation.signs 8 0x321032a53175a38453747154749243824372534132707120312043a85397)) = box36647_13_gram82_run40 := by decide +kernel

private def box36647_13_gram82_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram82_run40.bind (run row36647Orientation.signs 7 0x321032a53175a384537471547492))).map Grid.toRows)
private def box36647_13_gram82_run48 : Option (Grid 11) := box36647_13_gram82_run48Rows.map Grid.ofRows
private theorem box36647_13_gram82_run48_eq : (box36647_13_gram82_run40.bind (run row36647Orientation.signs 7 0x321032a53175a384537471547492)) = box36647_13_gram82_run48 := by decide +kernel

private theorem box36647_13_gram82_run : box36647_13_gram80_right.bind (run row36647Orientation.signs 55 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a38432848654725470838273749243728742327085a682a68065865472547083749260528742506185a682a6806586549254725460525061502185a642a67495a465426521659564856486546154) = box36647_13_gram82_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a38432848654725470838273749243728742327085a682a68065865472547083749260528742506185a682a6806586549254725460525061502185a642a67495a465426521659564856486546154 box36647_13_gram82_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a38432848654725470838273749243728742327085a682a68065865472547083749260528742506185a682a6806586549254725460525061502185a642a6 box36647_13_gram82_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a38432848654725470838273749243728742327085a682a68065865472547083749260528742506185a682a68065 box36647_13_gram82_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a38432848654725470838273749243728742327085a682a6806586547254 box36647_13_gram82_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a384328486547254708382737492 box36647_13_gram82_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x321032a53175a38453747154749243824372534132707120312043a85397 box36647_13_gram82_run40_eq (box36647_13_gram82_run48_eq))))))

def box36647_13_gram82 : Tree 11 := .close 55 0x321032a53175a38453747154749243824372534132707120312043a8539782a6a38432848654725470838273749243728742327085a682a68065865472547083749260528742506185a682a6806586549254725460525061502185a642a67495a465426521659564856486546154
private theorem box36647_13_gram82_checked : box36647_13_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram82_run (by decide +kernel)

def box36647_13_gram80 : Tree 11 := .split 7 0x85a6865485a686a4a465a2656152 4 6 (-187858038704700) box36647_13_gram81 box36647_13_gram82
private theorem box36647_13_gram80_checked : box36647_13_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram79_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram80_run box36647_13_gram80_left_eq box36647_13_gram80_right_eq box36647_13_gram81_checked box36647_13_gram82_checked

private def box36647_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram79_right.bind (run row36647Orientation.signs 7 0x85a6865485a686a4a465a2656152))).map Grid.toRows)
private def box36647_13_gram83_run0 : Option (Grid 11) := box36647_13_gram83_run0Rows.map Grid.ofRows
private theorem box36647_13_gram83_run0_eq : (box36647_13_gram79_right.bind (run row36647Orientation.signs 7 0x85a6865485a686a4a465a2656152)) = box36647_13_gram83_run0 := by decide +kernel

private theorem box36647_13_gram83_run : box36647_13_gram79_right.bind (run row36647Orientation.signs 7 0x85a6865485a686a4a465a2656152) = box36647_13_gram83_run0 :=
  box36647_13_gram83_run0_eq

private def box36647_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram83_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram83_left : Option (Grid 11) := box36647_13_gram83_leftRows.map Grid.ofRows
private theorem box36647_13_gram83_left_eq : splitChild? row36647Orientation.signs box36647_13_gram83_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram83_left := by decide +kernel

private def box36647_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram83_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram83_right : Option (Grid 11) := box36647_13_gram83_rightRows.map Grid.ofRows
private theorem box36647_13_gram83_right_eq : splitChild? row36647Orientation.signs box36647_13_gram83_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram83_right := by decide +kernel

private def box36647_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram83_left.bind (run row36647Orientation.signs 8 0x5431312032105397438521656194918493543254815431545342539785a69385438598648654539785a681658654938285a682a69864856486549254915485a642a68694956486546154))).map Grid.toRows)
private def box36647_13_gram84_run0 : Option (Grid 11) := box36647_13_gram84_run0Rows.map Grid.ofRows
private theorem box36647_13_gram84_run0_eq : (box36647_13_gram83_left.bind (run row36647Orientation.signs 8 0x5431312032105397438521656194918493543254815431545342539785a69385438598648654539785a681658654938285a682a69864856486549254915485a642a68694956486546154)) = box36647_13_gram84_run0 := by decide +kernel

private def box36647_13_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram84_run0.bind (run row36647Orientation.signs 8 0x5431312032105397438521656194918493543254815431545342539785a69385438598648654539785a681658654938285a682a6986485648654))).map Grid.toRows)
private def box36647_13_gram84_run8 : Option (Grid 11) := box36647_13_gram84_run8Rows.map Grid.ofRows
private theorem box36647_13_gram84_run8_eq : (box36647_13_gram84_run0.bind (run row36647Orientation.signs 8 0x5431312032105397438521656194918493543254815431545342539785a69385438598648654539785a681658654938285a682a6986485648654)) = box36647_13_gram84_run8 := by decide +kernel

private def box36647_13_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram84_run8.bind (run row36647Orientation.signs 8 0x5431312032105397438521656194918493543254815431545342539785a69385438598648654539785a6))).map Grid.toRows)
private def box36647_13_gram84_run16 : Option (Grid 11) := box36647_13_gram84_run16Rows.map Grid.ofRows
private theorem box36647_13_gram84_run16_eq : (box36647_13_gram84_run8.bind (run row36647Orientation.signs 8 0x5431312032105397438521656194918493543254815431545342539785a69385438598648654539785a6)) = box36647_13_gram84_run16 := by decide +kernel

private def box36647_13_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram84_run16.bind (run row36647Orientation.signs 8 0x5431312032105397438521656194918493543254815431545342))).map Grid.toRows)
private def box36647_13_gram84_run24 : Option (Grid 11) := box36647_13_gram84_run24Rows.map Grid.ofRows
private theorem box36647_13_gram84_run24_eq : (box36647_13_gram84_run16.bind (run row36647Orientation.signs 8 0x5431312032105397438521656194918493543254815431545342)) = box36647_13_gram84_run24 := by decide +kernel

private def box36647_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram84_run24.bind (run row36647Orientation.signs 5 0x54313120321053974385))).map Grid.toRows)
private def box36647_13_gram84_run32 : Option (Grid 11) := box36647_13_gram84_run32Rows.map Grid.ofRows
private theorem box36647_13_gram84_run32_eq : (box36647_13_gram84_run24.bind (run row36647Orientation.signs 5 0x54313120321053974385)) = box36647_13_gram84_run32 := by decide +kernel

private theorem box36647_13_gram84_run : box36647_13_gram83_left.bind (run row36647Orientation.signs 37 0x5431312032105397438521656194918493543254815431545342539785a69385438598648654539785a681658654938285a682a69864856486549254915485a642a68694956486546154) = box36647_13_gram84_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x5431312032105397438521656194918493543254815431545342539785a69385438598648654539785a681658654938285a682a69864856486549254915485a642a68694956486546154 box36647_13_gram84_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x5431312032105397438521656194918493543254815431545342539785a69385438598648654539785a681658654938285a682a6986485648654 box36647_13_gram84_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x5431312032105397438521656194918493543254815431545342539785a69385438598648654539785a6 box36647_13_gram84_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x5431312032105397438521656194918493543254815431545342 box36647_13_gram84_run24_eq (box36647_13_gram84_run32_eq))))

def box36647_13_gram84 : Tree 11 := .close 37 0x5431312032105397438521656194918493543254815431545342539785a69385438598648654539785a681658654938285a682a69864856486549254915485a642a68694956486546154
private theorem box36647_13_gram84_checked : box36647_13_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram83_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram84_run (by decide +kernel)

private def box36647_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram83_right.bind (run row36647Orientation.signs 8 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742327085a682a6986486547254715480547083749287425061804185a6865492547254915460524051502185a682a681a67495a4654265a1652165956486546154))).map Grid.toRows)
private def box36647_13_gram85_run0 : Option (Grid 11) := box36647_13_gram85_run0Rows.map Grid.ofRows
private theorem box36647_13_gram85_run0_eq : (box36647_13_gram83_right.bind (run row36647Orientation.signs 8 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742327085a682a6986486547254715480547083749287425061804185a6865492547254915460524051502185a682a681a67495a4654265a1652165956486546154)) = box36647_13_gram85_run0 := by decide +kernel

private def box36647_13_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram85_run0.bind (run row36647Orientation.signs 8 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742327085a682a6986486547254715480547083749287425061804185a6865492547254915460524051502185a682a681a6))).map Grid.toRows)
private def box36647_13_gram85_run8 : Option (Grid 11) := box36647_13_gram85_run8Rows.map Grid.ofRows
private theorem box36647_13_gram85_run8_eq : (box36647_13_gram85_run0.bind (run row36647Orientation.signs 8 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742327085a682a6986486547254715480547083749287425061804185a6865492547254915460524051502185a682a681a6)) = box36647_13_gram85_run8 := by decide +kernel

private def box36647_13_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram85_run8.bind (run row36647Orientation.signs 8 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742327085a682a6986486547254715480547083749287425061804185a686549254))).map Grid.toRows)
private def box36647_13_gram85_run16 : Option (Grid 11) := box36647_13_gram85_run16Rows.map Grid.ofRows
private theorem box36647_13_gram85_run16_eq : (box36647_13_gram85_run8.bind (run row36647Orientation.signs 8 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742327085a682a6986486547254715480547083749287425061804185a686549254)) = box36647_13_gram85_run16 := by decide +kernel

private def box36647_13_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram85_run16.bind (run row36647Orientation.signs 8 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742327085a682a698648654725471548054))).map Grid.toRows)
private def box36647_13_gram85_run24 : Option (Grid 11) := box36647_13_gram85_run24Rows.map Grid.ofRows
private theorem box36647_13_gram85_run24_eq : (box36647_13_gram85_run16.bind (run row36647Orientation.signs 8 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742327085a682a698648654725471548054)) = box36647_13_gram85_run24 := by decide +kernel

private def box36647_13_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram85_run24.bind (run row36647Orientation.signs 8 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742))).map Grid.toRows)
private def box36647_13_gram85_run32 : Option (Grid 11) := box36647_13_gram85_run32Rows.map Grid.ofRows
private theorem box36647_13_gram85_run32_eq : (box36647_13_gram85_run24.bind (run row36647Orientation.signs 8 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742)) = box36647_13_gram85_run32 := by decide +kernel

private def box36647_13_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram85_run32.bind (run row36647Orientation.signs 8 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a38498648654))).map Grid.toRows)
private def box36647_13_gram85_run40 : Option (Grid 11) := box36647_13_gram85_run40Rows.map Grid.ofRows
private theorem box36647_13_gram85_run40_eq : (box36647_13_gram85_run32.bind (run row36647Orientation.signs 8 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a38498648654)) = box36647_13_gram85_run40 := by decide +kernel

private def box36647_13_gram85_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram85_run40.bind (run row36647Orientation.signs 8 0x50434072504243714071745143514051534171203120539750973284325471547083827374929382438243728072874274519041))).map Grid.toRows)
private def box36647_13_gram85_run48 : Option (Grid 11) := box36647_13_gram85_run48Rows.map Grid.ofRows
private theorem box36647_13_gram85_run48_eq : (box36647_13_gram85_run40.bind (run row36647Orientation.signs 8 0x50434072504243714071745143514051534171203120539750973284325471547083827374929382438243728072874274519041)) = box36647_13_gram85_run48 := by decide +kernel

private def box36647_13_gram85_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram85_run48.bind (run row36647Orientation.signs 8 0x504340725042437140717451435140515341712031205397509732843254715470838273))).map Grid.toRows)
private def box36647_13_gram85_run56 : Option (Grid 11) := box36647_13_gram85_run56Rows.map Grid.ofRows
private theorem box36647_13_gram85_run56_eq : (box36647_13_gram85_run48.bind (run row36647Orientation.signs 8 0x504340725042437140717451435140515341712031205397509732843254715470838273)) = box36647_13_gram85_run56 := by decide +kernel

private def box36647_13_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram85_run56.bind (run row36647Orientation.signs 8 0x5043407250424371407174514351405153417120))).map Grid.toRows)
private def box36647_13_gram85_run64 : Option (Grid 11) := box36647_13_gram85_run64Rows.map Grid.ofRows
private theorem box36647_13_gram85_run64_eq : (box36647_13_gram85_run56.bind (run row36647Orientation.signs 8 0x5043407250424371407174514351405153417120)) = box36647_13_gram85_run64 := by decide +kernel

private def box36647_13_gram85_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram85_run64.bind (run row36647Orientation.signs 2 0x50434072))).map Grid.toRows)
private def box36647_13_gram85_run72 : Option (Grid 11) := box36647_13_gram85_run72Rows.map Grid.ofRows
private theorem box36647_13_gram85_run72_eq : (box36647_13_gram85_run64.bind (run row36647Orientation.signs 2 0x50434072)) = box36647_13_gram85_run72 := by decide +kernel

private theorem box36647_13_gram85_run : box36647_13_gram83_right.bind (run row36647Orientation.signs 74 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742327085a682a6986486547254715480547083749287425061804185a6865492547254915460524051502185a682a681a67495a4654265a1652165956486546154) = box36647_13_gram85_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742327085a682a6986486547254715480547083749287425061804185a6865492547254915460524051502185a682a681a67495a4654265a1652165956486546154 box36647_13_gram85_run0_eq (run_from_eq row36647Orientation.signs 8 58 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742327085a682a6986486547254715480547083749287425061804185a6865492547254915460524051502185a682a681a6 box36647_13_gram85_run8_eq (run_from_eq row36647Orientation.signs 8 50 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742327085a682a6986486547254715480547083749287425061804185a686549254 box36647_13_gram85_run16_eq (run_from_eq row36647Orientation.signs 8 42 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742327085a682a698648654725471548054 box36647_13_gram85_run24_eq (run_from_eq row36647Orientation.signs 8 34 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742 box36647_13_gram85_run32_eq (run_from_eq row36647Orientation.signs 8 26 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a38498648654 box36647_13_gram85_run40_eq (run_from_eq row36647Orientation.signs 8 18 0x50434072504243714071745143514051534171203120539750973284325471547083827374929382438243728072874274519041 box36647_13_gram85_run48_eq (run_from_eq row36647Orientation.signs 8 10 0x504340725042437140717451435140515341712031205397509732843254715470838273 box36647_13_gram85_run56_eq (run_from_eq row36647Orientation.signs 8 2 0x5043407250424371407174514351405153417120 box36647_13_gram85_run64_eq (box36647_13_gram85_run72_eq)))))))))

def box36647_13_gram85 : Tree 11 := .close 74 0x504340725042437140717451435140515341712031205397509732843254715470838273749293824382437280728742745190413270712043a8539782a6a3849864865472547083827374929382437240728742327085a682a6986486547254715480547083749287425061804185a6865492547254915460524051502185a682a681a67495a4654265a1652165956486546154
private theorem box36647_13_gram85_checked : box36647_13_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram85_run (by decide +kernel)

def box36647_13_gram83 : Tree 11 := .split 7 0x85a6865485a686a4a465a2656152 4 6 (-187858038704700) box36647_13_gram84 box36647_13_gram85
private theorem box36647_13_gram83_checked : box36647_13_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram79_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram83_run box36647_13_gram83_left_eq box36647_13_gram83_right_eq box36647_13_gram84_checked box36647_13_gram85_checked

def box36647_13_gram79 : Tree 11 := .split 3 0x43a8a4654251 5 6 (88835589508000) box36647_13_gram80 box36647_13_gram83
private theorem box36647_13_gram79_checked : box36647_13_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram78_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram79_run box36647_13_gram79_left_eq box36647_13_gram79_right_eq box36647_13_gram80_checked box36647_13_gram83_checked

private def box36647_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram78_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_13_gram86_run0 : Option (Grid 11) := box36647_13_gram86_run0Rows.map Grid.ofRows
private theorem box36647_13_gram86_run0_eq : (box36647_13_gram78_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_13_gram86_run0 := by decide +kernel

private theorem box36647_13_gram86_run : box36647_13_gram78_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_13_gram86_run0 :=
  box36647_13_gram86_run0_eq

private def box36647_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram86_run0 0 0 5 6 (88835589508000) false).map Grid.toRows)
private def box36647_13_gram86_left : Option (Grid 11) := box36647_13_gram86_leftRows.map Grid.ofRows
private theorem box36647_13_gram86_left_eq : splitChild? row36647Orientation.signs box36647_13_gram86_run0 0 0 5 6 (88835589508000) false = box36647_13_gram86_left := by decide +kernel

private def box36647_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram86_run0 0 0 5 6 (88835589508000) true).map Grid.toRows)
private def box36647_13_gram86_right : Option (Grid 11) := box36647_13_gram86_rightRows.map Grid.ofRows
private theorem box36647_13_gram86_right_eq : splitChild? row36647Orientation.signs box36647_13_gram86_run0 0 0 5 6 (88835589508000) true = box36647_13_gram86_right := by decide +kernel

private def box36647_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram86_left.bind (run row36647Orientation.signs 3 0xa26542656152))).map Grid.toRows)
private def box36647_13_gram87_run0 : Option (Grid 11) := box36647_13_gram87_run0Rows.map Grid.ofRows
private theorem box36647_13_gram87_run0_eq : (box36647_13_gram86_left.bind (run row36647Orientation.signs 3 0xa26542656152)) = box36647_13_gram87_run0 := by decide +kernel

private theorem box36647_13_gram87_run : box36647_13_gram86_left.bind (run row36647Orientation.signs 3 0xa26542656152) = box36647_13_gram87_run0 :=
  box36647_13_gram87_run0_eq

private def box36647_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram87_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram87_left : Option (Grid 11) := box36647_13_gram87_leftRows.map Grid.ofRows
private theorem box36647_13_gram87_left_eq : splitChild? row36647Orientation.signs box36647_13_gram87_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram87_left := by decide +kernel

private def box36647_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram87_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram87_right : Option (Grid 11) := box36647_13_gram87_rightRows.map Grid.ofRows
private theorem box36647_13_gram87_right_eq : splitChild? row36647Orientation.signs box36647_13_gram87_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram87_right := by decide +kernel

private def box36647_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram87_left.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654725470837492874285a682a68654725485a686547492804185a681a6865485a685648654925472544051502143a885a642a67495a465a1652165869495646154))).map Grid.toRows)
private def box36647_13_gram88_run0 : Option (Grid 11) := box36647_13_gram88_run0Rows.map Grid.ofRows
private theorem box36647_13_gram88_run0_eq : (box36647_13_gram87_left.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654725470837492874285a682a68654725485a686547492804185a681a6865485a685648654925472544051502143a885a642a67495a465a1652165869495646154)) = box36647_13_gram88_run0 := by decide +kernel

private def box36647_13_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram88_run0.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654725470837492874285a682a68654725485a686547492804185a681a6865485a685648654925472544051502143a885a6))).map Grid.toRows)
private def box36647_13_gram88_run8 : Option (Grid 11) := box36647_13_gram88_run8Rows.map Grid.ofRows
private theorem box36647_13_gram88_run8_eq : (box36647_13_gram88_run0.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654725470837492874285a682a68654725485a686547492804185a681a6865485a685648654925472544051502143a885a6)) = box36647_13_gram88_run8 := by decide +kernel

private def box36647_13_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram88_run8.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654725470837492874285a682a68654725485a686547492804185a681a6865485a6))).map Grid.toRows)
private def box36647_13_gram88_run16 : Option (Grid 11) := box36647_13_gram88_run16Rows.map Grid.ofRows
private theorem box36647_13_gram88_run16_eq : (box36647_13_gram88_run8.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654725470837492874285a682a68654725485a686547492804185a681a6865485a6)) = box36647_13_gram88_run16 := by decide +kernel

private def box36647_13_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram88_run16.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654725470837492874285a682a686547254))).map Grid.toRows)
private def box36647_13_gram88_run24 : Option (Grid 11) := box36647_13_gram88_run24Rows.map Grid.ofRows
private theorem box36647_13_gram88_run24_eq : (box36647_13_gram88_run16.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654725470837492874285a682a686547254)) = box36647_13_gram88_run24 := by decide +kernel

private def box36647_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram88_run24.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654))).map Grid.toRows)
private def box36647_13_gram88_run32 : Option (Grid 11) := box36647_13_gram88_run32Rows.map Grid.ofRows
private theorem box36647_13_gram88_run32_eq : (box36647_13_gram88_run24.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654)) = box36647_13_gram88_run32 := by decide +kernel

private def box36647_13_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram88_run32.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438593547254325453424385))).map Grid.toRows)
private def box36647_13_gram88_run40 : Option (Grid 11) := box36647_13_gram88_run40Rows.map Grid.ofRows
private theorem box36647_13_gram88_run40_eq : (box36647_13_gram88_run32.bind (run row36647Orientation.signs 8 0x65949574745374924351534131205397438593547254325453424385)) = box36647_13_gram88_run40 := by decide +kernel

private def box36647_13_gram88_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram88_run40.bind (run row36647Orientation.signs 6 0x659495747453749243515341))).map Grid.toRows)
private def box36647_13_gram88_run48 : Option (Grid 11) := box36647_13_gram88_run48Rows.map Grid.ofRows
private theorem box36647_13_gram88_run48_eq : (box36647_13_gram88_run40.bind (run row36647Orientation.signs 6 0x659495747453749243515341)) = box36647_13_gram88_run48 := by decide +kernel

private theorem box36647_13_gram88_run : box36647_13_gram87_left.bind (run row36647Orientation.signs 54 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654725470837492874285a682a68654725485a686547492804185a681a6865485a685648654925472544051502143a885a642a67495a465a1652165869495646154) = box36647_13_gram88_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654725470837492874285a682a68654725485a686547492804185a681a6865485a685648654925472544051502143a885a642a67495a465a1652165869495646154 box36647_13_gram88_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654725470837492874285a682a68654725485a686547492804185a681a6865485a685648654925472544051502143a885a6 box36647_13_gram88_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654725470837492874285a682a68654725485a686547492804185a681a6865485a6 box36647_13_gram88_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654725470837492874285a682a686547254 box36647_13_gram88_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654 box36647_13_gram88_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x65949574745374924351534131205397438593547254325453424385 box36647_13_gram88_run40_eq (box36647_13_gram88_run48_eq))))))

def box36647_13_gram88 : Tree 11 := .close 54 0x65949574745374924351534131205397438593547254325453424385539774929382327085a682a698648654725470837492874285a682a68654725485a686547492804185a681a6865485a685648654925472544051502143a885a642a67495a465a1652165869495646154
private theorem box36647_13_gram88_checked : box36647_13_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram87_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram88_run (by decide +kernel)

private def box36647_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram87_right.bind (run row36647Orientation.signs 8 0x714374924382317243713271745132708230712031203284725471547083827380737492437287427021712082a9986472547154708374928742804182a681a686a4a96492547254405150217495a4654265a165216595646154))).map Grid.toRows)
private def box36647_13_gram89_run0 : Option (Grid 11) := box36647_13_gram89_run0Rows.map Grid.ofRows
private theorem box36647_13_gram89_run0_eq : (box36647_13_gram87_right.bind (run row36647Orientation.signs 8 0x714374924382317243713271745132708230712031203284725471547083827380737492437287427021712082a9986472547154708374928742804182a681a686a4a96492547254405150217495a4654265a165216595646154)) = box36647_13_gram89_run0 := by decide +kernel

private def box36647_13_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram89_run0.bind (run row36647Orientation.signs 8 0x714374924382317243713271745132708230712031203284725471547083827380737492437287427021712082a9986472547154708374928742804182a681a686a4a964925472544051))).map Grid.toRows)
private def box36647_13_gram89_run8 : Option (Grid 11) := box36647_13_gram89_run8Rows.map Grid.ofRows
private theorem box36647_13_gram89_run8_eq : (box36647_13_gram89_run0.bind (run row36647Orientation.signs 8 0x714374924382317243713271745132708230712031203284725471547083827380737492437287427021712082a9986472547154708374928742804182a681a686a4a964925472544051)) = box36647_13_gram89_run8 := by decide +kernel

private def box36647_13_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram89_run8.bind (run row36647Orientation.signs 8 0x714374924382317243713271745132708230712031203284725471547083827380737492437287427021712082a9986472547154708374928742))).map Grid.toRows)
private def box36647_13_gram89_run16 : Option (Grid 11) := box36647_13_gram89_run16Rows.map Grid.ofRows
private theorem box36647_13_gram89_run16_eq : (box36647_13_gram89_run8.bind (run row36647Orientation.signs 8 0x714374924382317243713271745132708230712031203284725471547083827380737492437287427021712082a9986472547154708374928742)) = box36647_13_gram89_run16 := by decide +kernel

private def box36647_13_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram89_run16.bind (run row36647Orientation.signs 8 0x714374924382317243713271745132708230712031203284725471547083827380737492437287427021))).map Grid.toRows)
private def box36647_13_gram89_run24 : Option (Grid 11) := box36647_13_gram89_run24Rows.map Grid.ofRows
private theorem box36647_13_gram89_run24_eq : (box36647_13_gram89_run16.bind (run row36647Orientation.signs 8 0x714374924382317243713271745132708230712031203284725471547083827380737492437287427021)) = box36647_13_gram89_run24 := by decide +kernel

private def box36647_13_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram89_run24.bind (run row36647Orientation.signs 8 0x7143749243823172437132717451327082307120312032847254))).map Grid.toRows)
private def box36647_13_gram89_run32 : Option (Grid 11) := box36647_13_gram89_run32Rows.map Grid.ofRows
private theorem box36647_13_gram89_run32_eq : (box36647_13_gram89_run24.bind (run row36647Orientation.signs 8 0x7143749243823172437132717451327082307120312032847254)) = box36647_13_gram89_run32 := by decide +kernel

private def box36647_13_gram89_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram89_run32.bind (run row36647Orientation.signs 5 0x71437492438231724371))).map Grid.toRows)
private def box36647_13_gram89_run40 : Option (Grid 11) := box36647_13_gram89_run40Rows.map Grid.ofRows
private theorem box36647_13_gram89_run40_eq : (box36647_13_gram89_run32.bind (run row36647Orientation.signs 5 0x71437492438231724371)) = box36647_13_gram89_run40 := by decide +kernel

private theorem box36647_13_gram89_run : box36647_13_gram87_right.bind (run row36647Orientation.signs 45 0x714374924382317243713271745132708230712031203284725471547083827380737492437287427021712082a9986472547154708374928742804182a681a686a4a96492547254405150217495a4654265a165216595646154) = box36647_13_gram89_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x714374924382317243713271745132708230712031203284725471547083827380737492437287427021712082a9986472547154708374928742804182a681a686a4a96492547254405150217495a4654265a165216595646154 box36647_13_gram89_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x714374924382317243713271745132708230712031203284725471547083827380737492437287427021712082a9986472547154708374928742804182a681a686a4a964925472544051 box36647_13_gram89_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x714374924382317243713271745132708230712031203284725471547083827380737492437287427021712082a9986472547154708374928742 box36647_13_gram89_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x714374924382317243713271745132708230712031203284725471547083827380737492437287427021 box36647_13_gram89_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x7143749243823172437132717451327082307120312032847254 box36647_13_gram89_run32_eq (box36647_13_gram89_run40_eq)))))

def box36647_13_gram89 : Tree 11 := .close 45 0x714374924382317243713271745132708230712031203284725471547083827380737492437287427021712082a9986472547154708374928742804182a681a686a4a96492547254405150217495a4654265a165216595646154
private theorem box36647_13_gram89_checked : box36647_13_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram87_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram89_run (by decide +kernel)

def box36647_13_gram87 : Tree 11 := .split 3 0xa26542656152 4 6 (-187858038704700) box36647_13_gram88 box36647_13_gram89
private theorem box36647_13_gram87_checked : box36647_13_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram86_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram87_run box36647_13_gram87_left_eq box36647_13_gram87_right_eq box36647_13_gram88_checked box36647_13_gram89_checked

private def box36647_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram86_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_13_gram90_run0 : Option (Grid 11) := box36647_13_gram90_run0Rows.map Grid.ofRows
private theorem box36647_13_gram90_run0_eq : (box36647_13_gram86_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_13_gram90_run0 := by decide +kernel

private theorem box36647_13_gram90_run : box36647_13_gram86_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_13_gram90_run0 :=
  box36647_13_gram90_run0_eq

private def box36647_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram90_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram90_left : Option (Grid 11) := box36647_13_gram90_leftRows.map Grid.ofRows
private theorem box36647_13_gram90_left_eq : splitChild? row36647Orientation.signs box36647_13_gram90_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram90_left := by decide +kernel

private def box36647_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram90_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram90_right : Option (Grid 11) := box36647_13_gram90_rightRows.map Grid.ofRows
private theorem box36647_13_gram90_right_eq : splitChild? row36647Orientation.signs box36647_13_gram90_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram90_right := by decide +kernel

private def box36647_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram90_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654502185a642a681a67495a465a1652165869495646154))).map Grid.toRows)
private def box36647_13_gram91_run0 : Option (Grid 11) := box36647_13_gram91_run0Rows.map Grid.ofRows
private theorem box36647_13_gram91_run0_eq : (box36647_13_gram90_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654502185a642a681a67495a465a1652165869495646154)) = box36647_13_gram91_run0 := by decide +kernel

private def box36647_13_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram91_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654502185a642a6))).map Grid.toRows)
private def box36647_13_gram91_run8 : Option (Grid 11) := box36647_13_gram91_run8Rows.map Grid.ofRows
private theorem box36647_13_gram91_run8_eq : (box36647_13_gram91_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654502185a642a6)) = box36647_13_gram91_run8 := by decide +kernel

private def box36647_13_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram91_run8.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_13_gram91_run16 : Option (Grid 11) := box36647_13_gram91_run16Rows.map Grid.ofRows
private theorem box36647_13_gram91_run16_eq : (box36647_13_gram91_run8.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_13_gram91_run16 := by decide +kernel

private theorem box36647_13_gram91_run : box36647_13_gram90_left.bind (run row36647Orientation.signs 17 0x85a6865485a6865485a68654502185a642a681a67495a465a1652165869495646154) = box36647_13_gram91_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a6865485a6865485a68654502185a642a681a67495a465a1652165869495646154 box36647_13_gram91_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a6865485a6865485a68654502185a642a6 box36647_13_gram91_run8_eq (box36647_13_gram91_run16_eq))

private def box36647_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram91_run16 0 0 4 5 (45513267984445) false).map Grid.toRows)
private def box36647_13_gram91_left : Option (Grid 11) := box36647_13_gram91_leftRows.map Grid.ofRows
private theorem box36647_13_gram91_left_eq : splitChild? row36647Orientation.signs box36647_13_gram91_run16 0 0 4 5 (45513267984445) false = box36647_13_gram91_left := by decide +kernel

private def box36647_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram91_run16 0 0 4 5 (45513267984445) true).map Grid.toRows)
private def box36647_13_gram91_right : Option (Grid 11) := box36647_13_gram91_rightRows.map Grid.ofRows
private theorem box36647_13_gram91_right_eq : splitChild? row36647Orientation.signs box36647_13_gram91_run16 0 0 4 5 (45513267984445) true = box36647_13_gram91_right := by decide +kernel

private def box36647_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram91_left.bind (run row36647Orientation.signs 8 0x9574745171207254715470838742804182a67495426595648654725481544051))).map Grid.toRows)
private def box36647_13_gram92_run0 : Option (Grid 11) := box36647_13_gram92_run0Rows.map Grid.ofRows
private theorem box36647_13_gram92_run0_eq : (box36647_13_gram91_left.bind (run row36647Orientation.signs 8 0x9574745171207254715470838742804182a67495426595648654725481544051)) = box36647_13_gram92_run0 := by decide +kernel

private def box36647_13_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram92_run0.bind (run row36647Orientation.signs 8 0x95747451712072547154708387428041))).map Grid.toRows)
private def box36647_13_gram92_run8 : Option (Grid 11) := box36647_13_gram92_run8Rows.map Grid.ofRows
private theorem box36647_13_gram92_run8_eq : (box36647_13_gram92_run0.bind (run row36647Orientation.signs 8 0x95747451712072547154708387428041)) = box36647_13_gram92_run8 := by decide +kernel

private theorem box36647_13_gram92_run : box36647_13_gram91_left.bind (run row36647Orientation.signs 16 0x9574745171207254715470838742804182a67495426595648654725481544051) = box36647_13_gram92_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x9574745171207254715470838742804182a67495426595648654725481544051 box36647_13_gram92_run0_eq (box36647_13_gram92_run8_eq)

def box36647_13_gram92 : Tree 11 := .close 16 0x9574745171207254715470838742804182a67495426595648654725481544051
private theorem box36647_13_gram92_checked : box36647_13_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram91_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram92_run (by decide +kernel)

private def box36647_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram91_right.bind (run row36647Orientation.signs 8 0x6594957474517120725470838742804182a642a67495a465956472548154715442514051))).map Grid.toRows)
private def box36647_13_gram93_run0 : Option (Grid 11) := box36647_13_gram93_run0Rows.map Grid.ofRows
private theorem box36647_13_gram93_run0_eq : (box36647_13_gram91_right.bind (run row36647Orientation.signs 8 0x6594957474517120725470838742804182a642a67495a465956472548154715442514051)) = box36647_13_gram93_run0 := by decide +kernel

private def box36647_13_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram93_run0.bind (run row36647Orientation.signs 8 0x6594957474517120725470838742804182a642a6))).map Grid.toRows)
private def box36647_13_gram93_run8 : Option (Grid 11) := box36647_13_gram93_run8Rows.map Grid.ofRows
private theorem box36647_13_gram93_run8_eq : (box36647_13_gram93_run0.bind (run row36647Orientation.signs 8 0x6594957474517120725470838742804182a642a6)) = box36647_13_gram93_run8 := by decide +kernel

private def box36647_13_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram93_run8.bind (run row36647Orientation.signs 2 0x65949574))).map Grid.toRows)
private def box36647_13_gram93_run16 : Option (Grid 11) := box36647_13_gram93_run16Rows.map Grid.ofRows
private theorem box36647_13_gram93_run16_eq : (box36647_13_gram93_run8.bind (run row36647Orientation.signs 2 0x65949574)) = box36647_13_gram93_run16 := by decide +kernel

private theorem box36647_13_gram93_run : box36647_13_gram91_right.bind (run row36647Orientation.signs 18 0x6594957474517120725470838742804182a642a67495a465956472548154715442514051) = box36647_13_gram93_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x6594957474517120725470838742804182a642a67495a465956472548154715442514051 box36647_13_gram93_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x6594957474517120725470838742804182a642a6 box36647_13_gram93_run8_eq (box36647_13_gram93_run16_eq))

def box36647_13_gram93 : Tree 11 := .close 18 0x6594957474517120725470838742804182a642a67495a465956472548154715442514051
private theorem box36647_13_gram93_checked : box36647_13_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram93_run (by decide +kernel)

def box36647_13_gram91 : Tree 11 := .split 17 0x85a6865485a6865485a68654502185a642a681a67495a465a1652165869495646154 4 5 (45513267984445) box36647_13_gram92 box36647_13_gram93
private theorem box36647_13_gram91_checked : box36647_13_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram90_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram91_run box36647_13_gram91_left_eq box36647_13_gram91_right_eq box36647_13_gram92_checked box36647_13_gram93_checked

private def box36647_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram90_right.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254708374928742706176517451712042a692547254715470837492a452605287425061804182a642a681a686a492547254a45260524051502121a67495a4654265a16595646154))).map Grid.toRows)
private def box36647_13_gram94_run0 : Option (Grid 11) := box36647_13_gram94_run0Rows.map Grid.ofRows
private theorem box36647_13_gram94_run0_eq : (box36647_13_gram90_right.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254708374928742706176517451712042a692547254715470837492a452605287425061804182a642a681a686a492547254a45260524051502121a67495a4654265a16595646154)) = box36647_13_gram94_run0 := by decide +kernel

private def box36647_13_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram94_run0.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254708374928742706176517451712042a692547254715470837492a452605287425061804182a642a681a686a492547254a45260524051))).map Grid.toRows)
private def box36647_13_gram94_run8 : Option (Grid 11) := box36647_13_gram94_run8Rows.map Grid.ofRows
private theorem box36647_13_gram94_run8_eq : (box36647_13_gram94_run0.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254708374928742706176517451712042a692547254715470837492a452605287425061804182a642a681a686a492547254a45260524051)) = box36647_13_gram94_run8 := by decide +kernel

private def box36647_13_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram94_run8.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254708374928742706176517451712042a692547254715470837492a452605287425061804182a6))).map Grid.toRows)
private def box36647_13_gram94_run16 : Option (Grid 11) := box36647_13_gram94_run16Rows.map Grid.ofRows
private theorem box36647_13_gram94_run16_eq : (box36647_13_gram94_run8.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254708374928742706176517451712042a692547254715470837492a452605287425061804182a6)) = box36647_13_gram94_run16 := by decide +kernel

private def box36647_13_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram94_run16.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254708374928742706176517451712042a6925472547154))).map Grid.toRows)
private def box36647_13_gram94_run24 : Option (Grid 11) := box36647_13_gram94_run24Rows.map Grid.ofRows
private theorem box36647_13_gram94_run24_eq : (box36647_13_gram94_run16.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254708374928742706176517451712042a6925472547154)) = box36647_13_gram94_run24 := by decide +kernel

private def box36647_13_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram94_run24.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254708374928742))).map Grid.toRows)
private def box36647_13_gram94_run32 : Option (Grid 11) := box36647_13_gram94_run32Rows.map Grid.ofRows
private theorem box36647_13_gram94_run32_eq : (box36647_13_gram94_run24.bind (run row36647Orientation.signs 8 0x6594957474927451712092547254708374928742)) = box36647_13_gram94_run32 := by decide +kernel

private def box36647_13_gram94_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram94_run32.bind (run row36647Orientation.signs 2 0x65949574))).map Grid.toRows)
private def box36647_13_gram94_run40 : Option (Grid 11) := box36647_13_gram94_run40Rows.map Grid.ofRows
private theorem box36647_13_gram94_run40_eq : (box36647_13_gram94_run32.bind (run row36647Orientation.signs 2 0x65949574)) = box36647_13_gram94_run40 := by decide +kernel

private theorem box36647_13_gram94_run : box36647_13_gram90_right.bind (run row36647Orientation.signs 42 0x6594957474927451712092547254708374928742706176517451712042a692547254715470837492a452605287425061804182a642a681a686a492547254a45260524051502121a67495a4654265a16595646154) = box36647_13_gram94_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x6594957474927451712092547254708374928742706176517451712042a692547254715470837492a452605287425061804182a642a681a686a492547254a45260524051502121a67495a4654265a16595646154 box36647_13_gram94_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x6594957474927451712092547254708374928742706176517451712042a692547254715470837492a452605287425061804182a642a681a686a492547254a45260524051 box36647_13_gram94_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x6594957474927451712092547254708374928742706176517451712042a692547254715470837492a452605287425061804182a6 box36647_13_gram94_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x6594957474927451712092547254708374928742706176517451712042a6925472547154 box36647_13_gram94_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x6594957474927451712092547254708374928742 box36647_13_gram94_run32_eq (box36647_13_gram94_run40_eq)))))

def box36647_13_gram94 : Tree 11 := .close 42 0x6594957474927451712092547254708374928742706176517451712042a692547254715470837492a452605287425061804182a642a681a686a492547254a45260524051502121a67495a4654265a16595646154
private theorem box36647_13_gram94_checked : box36647_13_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram94_run (by decide +kernel)

def box36647_13_gram90 : Tree 11 := .split 2 0xa2656152 4 6 (-187858038704700) box36647_13_gram91 box36647_13_gram94
private theorem box36647_13_gram90_checked : box36647_13_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram86_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram90_run box36647_13_gram90_left_eq box36647_13_gram90_right_eq box36647_13_gram91_checked box36647_13_gram94_checked

def box36647_13_gram86 : Tree 11 := .split 1 0x4251 5 6 (88835589508000) box36647_13_gram87 box36647_13_gram90
private theorem box36647_13_gram86_checked : box36647_13_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram78_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram86_run box36647_13_gram86_left_eq box36647_13_gram86_right_eq box36647_13_gram87_checked box36647_13_gram90_checked

def box36647_13_gram78 : Tree 11 := .split 2 0x21656154 4 5 (39324364909651) box36647_13_gram79 box36647_13_gram86
theorem box36647_13_gram78_checked : box36647_13_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram62_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram78_run box36647_13_gram78_left_eq box36647_13_gram78_right_eq box36647_13_gram79_checked box36647_13_gram86_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
