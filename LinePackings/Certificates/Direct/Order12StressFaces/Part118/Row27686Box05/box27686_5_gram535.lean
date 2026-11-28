module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_5_gram535_run : box27686_5_gram534_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram534_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram534_left

private def box27686_5_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram534_left 0 0 1 7 (-39866347068119) false).map Grid.toRows)
private def box27686_5_gram535_left : Option (Grid 12) := box27686_5_gram535_leftRows.map Grid.ofRows
private theorem box27686_5_gram535_left_eq : splitChild? row27686Orientation.signs box27686_5_gram534_left 0 0 1 7 (-39866347068119) false = box27686_5_gram535_left := by decide +kernel

private def box27686_5_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram534_left 0 0 1 7 (-39866347068119) true).map Grid.toRows)
private def box27686_5_gram535_right : Option (Grid 12) := box27686_5_gram535_rightRows.map Grid.ofRows
private theorem box27686_5_gram535_right_eq : splitChild? row27686Orientation.signs box27686_5_gram534_left 0 0 1 7 (-39866347068119) true = box27686_5_gram535_right := by decide +kernel

private def box27686_5_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram535_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_5_gram536_run0 : Option (Grid 12) := box27686_5_gram536_run0Rows.map Grid.ofRows
private theorem box27686_5_gram536_run0_eq : (box27686_5_gram535_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_5_gram536_run0 := by decide +kernel

private theorem box27686_5_gram536_run : box27686_5_gram535_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_5_gram536_run0 :=
  box27686_5_gram536_run0_eq

private def box27686_5_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram536_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram536_left : Option (Grid 12) := box27686_5_gram536_leftRows.map Grid.ofRows
private theorem box27686_5_gram536_left_eq : splitChild? row27686Orientation.signs box27686_5_gram536_run0 0 0 1 10 (87017731008459) false = box27686_5_gram536_left := by decide +kernel

private def box27686_5_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram536_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram536_right : Option (Grid 12) := box27686_5_gram536_rightRows.map Grid.ofRows
private theorem box27686_5_gram536_right_eq : splitChild? row27686Orientation.signs box27686_5_gram536_run0 0 0 1 10 (87017731008459) true = box27686_5_gram536_right := by decide +kernel

private def box27686_5_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram536_left.bind (run row27686Orientation.signs 32 0x87418490981071988197917497838173807387a184a18091408198718741973190319174819397839173987197318490918091749783984084a7807387a1a471))).map Grid.toRows)
private def box27686_5_gram537_run0 : Option (Grid 12) := box27686_5_gram537_run0Rows.map Grid.ofRows
private theorem box27686_5_gram537_run0_eq : (box27686_5_gram536_left.bind (run row27686Orientation.signs 32 0x87418490981071988197917497838173807387a184a18091408198718741973190319174819397839173987197318490918091749783984084a7807387a1a471)) = box27686_5_gram537_run0 := by decide +kernel

private theorem box27686_5_gram537_run : box27686_5_gram536_left.bind (run row27686Orientation.signs 32 0x87418490981071988197917497838173807387a184a18091408198718741973190319174819397839173987197318490918091749783984084a7807387a1a471) = box27686_5_gram537_run0 :=
  box27686_5_gram537_run0_eq

def box27686_5_gram537 : Tree 12 := .close 32 0x87418490981071988197917497838173807387a184a18091408198718741973190319174819397839173987197318490918091749783984084a7807387a1a471
private theorem box27686_5_gram537_checked : box27686_5_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram536_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram537_run (by decide +kernel)

private def box27686_5_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram536_right.bind (run row27686Orientation.signs 30 0x98719173917497839871973191749783987197319174978391739871973191749783918098408493403198308473807387a1437143a787a3a471a371))).map Grid.toRows)
private def box27686_5_gram538_run0 : Option (Grid 12) := box27686_5_gram538_run0Rows.map Grid.ofRows
private theorem box27686_5_gram538_run0_eq : (box27686_5_gram536_right.bind (run row27686Orientation.signs 30 0x98719173917497839871973191749783987197319174978391739871973191749783918098408493403198308473807387a1437143a787a3a471a371)) = box27686_5_gram538_run0 := by decide +kernel

private theorem box27686_5_gram538_run : box27686_5_gram536_right.bind (run row27686Orientation.signs 30 0x98719173917497839871973191749783987197319174978391739871973191749783918098408493403198308473807387a1437143a787a3a471a371) = box27686_5_gram538_run0 :=
  box27686_5_gram538_run0_eq

private def box27686_5_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram538_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram538_left : Option (Grid 12) := box27686_5_gram538_leftRows.map Grid.ofRows
private theorem box27686_5_gram538_left_eq : splitChild? row27686Orientation.signs box27686_5_gram538_run0 0 0 3 7 (71905870424373) false = box27686_5_gram538_left := by decide +kernel

private def box27686_5_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram538_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram538_right : Option (Grid 12) := box27686_5_gram538_rightRows.map Grid.ofRows
private theorem box27686_5_gram538_right_eq : splitChild? row27686Orientation.signs box27686_5_gram538_run0 0 0 3 7 (71905870424373) true = box27686_5_gram538_right := by decide +kernel

private def box27686_5_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram538_left.bind (run row27686Orientation.signs 32 0x91a8a1877184a974917481749783987387a1a981a481a4718741973184907194a97481939173408184718741903184909810917497838473807387a181939173981091749783807343717031))).map Grid.toRows)
private def box27686_5_gram539_run0 : Option (Grid 12) := box27686_5_gram539_run0Rows.map Grid.ofRows
private theorem box27686_5_gram539_run0_eq : (box27686_5_gram538_left.bind (run row27686Orientation.signs 32 0x91a8a1877184a974917481749783987387a1a981a481a4718741973184907194a97481939173408184718741903184909810917497838473807387a181939173981091749783807343717031)) = box27686_5_gram539_run0 := by decide +kernel

private def box27686_5_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram539_run0.bind (run row27686Orientation.signs 6 0x91a8a1877184a97491748174))).map Grid.toRows)
private def box27686_5_gram539_run32 : Option (Grid 12) := box27686_5_gram539_run32Rows.map Grid.ofRows
private theorem box27686_5_gram539_run32_eq : (box27686_5_gram539_run0.bind (run row27686Orientation.signs 6 0x91a8a1877184a97491748174)) = box27686_5_gram539_run32 := by decide +kernel

private theorem box27686_5_gram539_run : box27686_5_gram538_left.bind (run row27686Orientation.signs 38 0x91a8a1877184a974917481749783987387a1a981a481a4718741973184907194a97481939173408184718741903184909810917497838473807387a181939173981091749783807343717031) = box27686_5_gram539_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x91a8a1877184a974917481749783987387a1a981a481a4718741973184907194a97481939173408184718741903184909810917497838473807387a181939173981091749783807343717031 box27686_5_gram539_run0_eq (box27686_5_gram539_run32_eq)

def box27686_5_gram539 : Tree 12 := .close 38 0x91a8a1877184a974917481749783987387a1a981a481a4718741973184907194a97481939173408184718741903184909810917497838473807387a181939173981091749783807343717031
private theorem box27686_5_gram539_checked : box27686_5_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram538_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram539_run (by decide +kernel)

private def box27686_5_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram538_right.bind (run row27686Orientation.signs 31 0x87a1879197819731719491748193978398739173817387a18741973171949174819397838473917387a18490981091748193978391738073987197317031))).map Grid.toRows)
private def box27686_5_gram540_run0 : Option (Grid 12) := box27686_5_gram540_run0Rows.map Grid.ofRows
private theorem box27686_5_gram540_run0_eq : (box27686_5_gram538_right.bind (run row27686Orientation.signs 31 0x87a1879197819731719491748193978398739173817387a18741973171949174819397838473917387a18490981091748193978391738073987197317031)) = box27686_5_gram540_run0 := by decide +kernel

private theorem box27686_5_gram540_run : box27686_5_gram538_right.bind (run row27686Orientation.signs 31 0x87a1879197819731719491748193978398739173817387a18741973171949174819397838473917387a18490981091748193978391738073987197317031) = box27686_5_gram540_run0 :=
  box27686_5_gram540_run0_eq

def box27686_5_gram540 : Tree 12 := .close 31 0x87a1879197819731719491748193978398739173817387a18741973171949174819397838473917387a18490981091748193978391738073987197317031
private theorem box27686_5_gram540_checked : box27686_5_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram538_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram540_run (by decide +kernel)

def box27686_5_gram538 : Tree 12 := .split 30 0x98719173917497839871973191749783987197319174978391739871973191749783918098408493403198308473807387a1437143a787a3a471a371 3 7 (71905870424373) box27686_5_gram539 box27686_5_gram540
private theorem box27686_5_gram538_checked : box27686_5_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram536_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram538_run box27686_5_gram538_left_eq box27686_5_gram538_right_eq box27686_5_gram539_checked box27686_5_gram540_checked

def box27686_5_gram536 : Tree 12 := .split 2 0x84717031 1 10 (87017731008459) box27686_5_gram537 box27686_5_gram538
private theorem box27686_5_gram536_checked : box27686_5_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram535_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram536_run box27686_5_gram536_left_eq box27686_5_gram536_right_eq box27686_5_gram537_checked box27686_5_gram538_checked

private def box27686_5_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram535_right.bind (run row27686Orientation.signs 7 0x3210217321303270a273a3717031))).map Grid.toRows)
private def box27686_5_gram541_run0 : Option (Grid 12) := box27686_5_gram541_run0Rows.map Grid.ofRows
private theorem box27686_5_gram541_run0_eq : (box27686_5_gram535_right.bind (run row27686Orientation.signs 7 0x3210217321303270a273a3717031)) = box27686_5_gram541_run0 := by decide +kernel

private theorem box27686_5_gram541_run : box27686_5_gram535_right.bind (run row27686Orientation.signs 7 0x3210217321303270a273a3717031) = box27686_5_gram541_run0 :=
  box27686_5_gram541_run0_eq

private def box27686_5_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram541_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram541_left : Option (Grid 12) := box27686_5_gram541_leftRows.map Grid.ofRows
private theorem box27686_5_gram541_left_eq : splitChild? row27686Orientation.signs box27686_5_gram541_run0 0 0 1 10 (87017731008459) false = box27686_5_gram541_left := by decide +kernel

private def box27686_5_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram541_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram541_right : Option (Grid 12) := box27686_5_gram541_rightRows.map Grid.ofRows
private theorem box27686_5_gram541_right_eq : splitChild? row27686Orientation.signs box27686_5_gram541_run0 0 0 1 10 (87017731008459) true = box27686_5_gram541_right := by decide +kernel

private def box27686_5_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram541_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_5_gram542_run0 : Option (Grid 12) := box27686_5_gram542_run0Rows.map Grid.ofRows
private theorem box27686_5_gram542_run0_eq : (box27686_5_gram541_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_5_gram542_run0 := by decide +kernel

private theorem box27686_5_gram542_run : box27686_5_gram541_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_5_gram542_run0 :=
  box27686_5_gram542_run0_eq

private def box27686_5_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram542_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram542_left : Option (Grid 12) := box27686_5_gram542_leftRows.map Grid.ofRows
private theorem box27686_5_gram542_left_eq : splitChild? row27686Orientation.signs box27686_5_gram542_run0 0 0 3 7 (71905870424373) false = box27686_5_gram542_left := by decide +kernel

private def box27686_5_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram542_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram542_right : Option (Grid 12) := box27686_5_gram542_rightRows.map Grid.ofRows
private theorem box27686_5_gram542_right_eq : splitChild? row27686Orientation.signs box27686_5_gram542_run0 0 0 3 7 (71905870424373) true = box27686_5_gram542_right := by decide +kernel

private def box27686_5_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram542_left.bind (run row27686Orientation.signs 11 0x817387a19830321081738073703287a1213032102173))).map Grid.toRows)
private def box27686_5_gram543_run0 : Option (Grid 12) := box27686_5_gram543_run0Rows.map Grid.ofRows
private theorem box27686_5_gram543_run0_eq : (box27686_5_gram542_left.bind (run row27686Orientation.signs 11 0x817387a19830321081738073703287a1213032102173)) = box27686_5_gram543_run0 := by decide +kernel

private theorem box27686_5_gram543_run : box27686_5_gram542_left.bind (run row27686Orientation.signs 11 0x817387a19830321081738073703287a1213032102173) = box27686_5_gram543_run0 :=
  box27686_5_gram543_run0_eq

private def box27686_5_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram543_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram543_left : Option (Grid 12) := box27686_5_gram543_leftRows.map Grid.ofRows
private theorem box27686_5_gram543_left_eq : splitChild? row27686Orientation.signs box27686_5_gram543_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram543_left := by decide +kernel

private def box27686_5_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram543_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram543_right : Option (Grid 12) := box27686_5_gram543_rightRows.map Grid.ofRows
private theorem box27686_5_gram543_right_eq : splitChild? row27686Orientation.signs box27686_5_gram543_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram543_right := by decide +kernel

private def box27686_5_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram543_left.bind (run row27686Orientation.signs 32 0x98b696a5a97495739871957195419731a621862161a996b886a561a5a685a974987491748493a98397838573a6538653635284a1987185715371437197319180632084a743a791749783a27382735273607287a175a1a471a3715371))).map Grid.toRows)
private def box27686_5_gram544_run0 : Option (Grid 12) := box27686_5_gram544_run0Rows.map Grid.ofRows
private theorem box27686_5_gram544_run0_eq : (box27686_5_gram543_left.bind (run row27686Orientation.signs 32 0x98b696a5a97495739871957195419731a621862161a996b886a561a5a685a974987491748493a98397838573a6538653635284a1987185715371437197319180632084a743a791749783a27382735273607287a175a1a471a3715371)) = box27686_5_gram544_run0 := by decide +kernel

private def box27686_5_gram544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram544_run0.bind (run row27686Orientation.signs 14 0x98b696a5a97495739871957195419731a621862161a996b886a561a5))).map Grid.toRows)
private def box27686_5_gram544_run32 : Option (Grid 12) := box27686_5_gram544_run32Rows.map Grid.ofRows
private theorem box27686_5_gram544_run32_eq : (box27686_5_gram544_run0.bind (run row27686Orientation.signs 14 0x98b696a5a97495739871957195419731a621862161a996b886a561a5)) = box27686_5_gram544_run32 := by decide +kernel

private theorem box27686_5_gram544_run : box27686_5_gram543_left.bind (run row27686Orientation.signs 46 0x98b696a5a97495739871957195419731a621862161a996b886a561a5a685a974987491748493a98397838573a6538653635284a1987185715371437197319180632084a743a791749783a27382735273607287a175a1a471a3715371) = box27686_5_gram544_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b696a5a97495739871957195419731a621862161a996b886a561a5a685a974987491748493a98397838573a6538653635284a1987185715371437197319180632084a743a791749783a27382735273607287a175a1a471a3715371 box27686_5_gram544_run0_eq (box27686_5_gram544_run32_eq)

def box27686_5_gram544 : Tree 12 := .close 46 0x98b696a5a97495739871957195419731a621862161a996b886a561a5a685a974987491748493a98397838573a6538653635284a1987185715371437197319180632084a743a791749783a27382735273607287a175a1a471a3715371
private theorem box27686_5_gram544_checked : box27686_5_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram543_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram544_run (by decide +kernel)

private def box27686_5_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram543_right.bind (run row27686Orientation.signs 32 0x82658673827352638562635276328621321063a886a561a5a68582658573827352738173a65386537653635287a185715371213063203210527381732173607275a1a3715371))).map Grid.toRows)
private def box27686_5_gram545_run0 : Option (Grid 12) := box27686_5_gram545_run0Rows.map Grid.ofRows
private theorem box27686_5_gram545_run0_eq : (box27686_5_gram543_right.bind (run row27686Orientation.signs 32 0x82658673827352638562635276328621321063a886a561a5a68582658573827352738173a65386537653635287a185715371213063203210527381732173607275a1a3715371)) = box27686_5_gram545_run0 := by decide +kernel

private def box27686_5_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram545_run0.bind (run row27686Orientation.signs 3 0x826586738273))).map Grid.toRows)
private def box27686_5_gram545_run32 : Option (Grid 12) := box27686_5_gram545_run32Rows.map Grid.ofRows
private theorem box27686_5_gram545_run32_eq : (box27686_5_gram545_run0.bind (run row27686Orientation.signs 3 0x826586738273)) = box27686_5_gram545_run32 := by decide +kernel

private theorem box27686_5_gram545_run : box27686_5_gram543_right.bind (run row27686Orientation.signs 35 0x82658673827352638562635276328621321063a886a561a5a68582658573827352738173a65386537653635287a185715371213063203210527381732173607275a1a3715371) = box27686_5_gram545_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x82658673827352638562635276328621321063a886a561a5a68582658573827352738173a65386537653635287a185715371213063203210527381732173607275a1a3715371 box27686_5_gram545_run0_eq (box27686_5_gram545_run32_eq)

def box27686_5_gram545 : Tree 12 := .close 35 0x82658673827352638562635276328621321063a886a561a5a68582658573827352738173a65386537653635287a185715371213063203210527381732173607275a1a3715371
private theorem box27686_5_gram545_checked : box27686_5_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram543_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram545_run (by decide +kernel)

def box27686_5_gram543 : Tree 12 := .split 11 0x817387a19830321081738073703287a1213032102173 1 7 (-28078501083034) box27686_5_gram544 box27686_5_gram545
private theorem box27686_5_gram543_checked : box27686_5_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram542_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram543_run box27686_5_gram543_left_eq box27686_5_gram543_right_eq box27686_5_gram544_checked box27686_5_gram545_checked

private def box27686_5_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram542_right.bind (run row27686Orientation.signs 4 0x2130321021302173))).map Grid.toRows)
private def box27686_5_gram546_run0 : Option (Grid 12) := box27686_5_gram546_run0Rows.map Grid.ofRows
private theorem box27686_5_gram546_run0_eq : (box27686_5_gram542_right.bind (run row27686Orientation.signs 4 0x2130321021302173)) = box27686_5_gram546_run0 := by decide +kernel

private theorem box27686_5_gram546_run : box27686_5_gram542_right.bind (run row27686Orientation.signs 4 0x2130321021302173) = box27686_5_gram546_run0 :=
  box27686_5_gram546_run0_eq

private def box27686_5_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram546_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram546_left : Option (Grid 12) := box27686_5_gram546_leftRows.map Grid.ofRows
private theorem box27686_5_gram546_left_eq : splitChild? row27686Orientation.signs box27686_5_gram546_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram546_left := by decide +kernel

private def box27686_5_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram546_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram546_right : Option (Grid 12) := box27686_5_gram546_rightRows.map Grid.ofRows
private theorem box27686_5_gram546_right_eq : splitChild? row27686Orientation.signs box27686_5_gram546_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram546_right := by decide +kernel

private def box27686_5_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram546_left.bind (run row27686Orientation.signs 32 0xa87187418490984071948193978391838173807387a140818471874190318031849091748193978391738173807387a198718471874197319031403191748493819397839843914384a1437184a084909180983043a784a5a073807387a18571a4715471a3717031))).map Grid.toRows)
private def box27686_5_gram547_run0 : Option (Grid 12) := box27686_5_gram547_run0Rows.map Grid.ofRows
private theorem box27686_5_gram547_run0_eq : (box27686_5_gram546_left.bind (run row27686Orientation.signs 32 0xa87187418490984071948193978391838173807387a140818471874190318031849091748193978391738173807387a198718471874197319031403191748493819397839843914384a1437184a084909180983043a784a5a073807387a18571a4715471a3717031)) = box27686_5_gram547_run0 := by decide +kernel

private def box27686_5_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram547_run0.bind (run row27686Orientation.signs 20 0xa87187418490984071948193978391838173807387a1408184718741903180318490917481939783))).map Grid.toRows)
private def box27686_5_gram547_run32 : Option (Grid 12) := box27686_5_gram547_run32Rows.map Grid.ofRows
private theorem box27686_5_gram547_run32_eq : (box27686_5_gram547_run0.bind (run row27686Orientation.signs 20 0xa87187418490984071948193978391838173807387a1408184718741903180318490917481939783)) = box27686_5_gram547_run32 := by decide +kernel

private theorem box27686_5_gram547_run : box27686_5_gram546_left.bind (run row27686Orientation.signs 52 0xa87187418490984071948193978391838173807387a140818471874190318031849091748193978391738173807387a198718471874197319031403191748493819397839843914384a1437184a084909180983043a784a5a073807387a18571a4715471a3717031) = box27686_5_gram547_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa87187418490984071948193978391838173807387a140818471874190318031849091748193978391738173807387a198718471874197319031403191748493819397839843914384a1437184a084909180983043a784a5a073807387a18571a4715471a3717031 box27686_5_gram547_run0_eq (box27686_5_gram547_run32_eq)

def box27686_5_gram547 : Tree 12 := .close 52 0xa87187418490984071948193978391838173807387a140818471874190318031849091748193978391738173807387a198718471874197319031403191748493819397839843914384a1437184a084909180983043a784a5a073807387a18571a4715471a3717031
private theorem box27686_5_gram547_checked : box27686_5_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram546_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram547_run (by decide +kernel)

private def box27686_5_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram546_right.bind (run row27686Orientation.signs 32 0x76517621213032106187218686756175826582735263763287a186717621321063a861a5a68563528571a62186212130321086a561a58573827352738173a6537653635287a1a27121306320321052738173607287a15371213032108173217387a175a1a37176517031))).map Grid.toRows)
private def box27686_5_gram548_run0 : Option (Grid 12) := box27686_5_gram548_run0Rows.map Grid.ofRows
private theorem box27686_5_gram548_run0_eq : (box27686_5_gram546_right.bind (run row27686Orientation.signs 32 0x76517621213032106187218686756175826582735263763287a186717621321063a861a5a68563528571a62186212130321086a561a58573827352738173a6537653635287a1a27121306320321052738173607287a15371213032108173217387a175a1a37176517031)) = box27686_5_gram548_run0 := by decide +kernel

private def box27686_5_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram548_run0.bind (run row27686Orientation.signs 21 0x76517621213032106187218686756175826582735263763287a186717621321063a861a5a68563528571))).map Grid.toRows)
private def box27686_5_gram548_run32 : Option (Grid 12) := box27686_5_gram548_run32Rows.map Grid.ofRows
private theorem box27686_5_gram548_run32_eq : (box27686_5_gram548_run0.bind (run row27686Orientation.signs 21 0x76517621213032106187218686756175826582735263763287a186717621321063a861a5a68563528571)) = box27686_5_gram548_run32 := by decide +kernel

private theorem box27686_5_gram548_run : box27686_5_gram546_right.bind (run row27686Orientation.signs 53 0x76517621213032106187218686756175826582735263763287a186717621321063a861a5a68563528571a62186212130321086a561a58573827352738173a6537653635287a1a27121306320321052738173607287a15371213032108173217387a175a1a37176517031) = box27686_5_gram548_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x76517621213032106187218686756175826582735263763287a186717621321063a861a5a68563528571a62186212130321086a561a58573827352738173a6537653635287a1a27121306320321052738173607287a15371213032108173217387a175a1a37176517031 box27686_5_gram548_run0_eq (box27686_5_gram548_run32_eq)

def box27686_5_gram548 : Tree 12 := .close 53 0x76517621213032106187218686756175826582735263763287a186717621321063a861a5a68563528571a62186212130321086a561a58573827352738173a6537653635287a1a27121306320321052738173607287a15371213032108173217387a175a1a37176517031
private theorem box27686_5_gram548_checked : box27686_5_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram546_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram548_run (by decide +kernel)

def box27686_5_gram546 : Tree 12 := .split 4 0x2130321021302173 1 7 (-28078501083034) box27686_5_gram547 box27686_5_gram548
private theorem box27686_5_gram546_checked : box27686_5_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram542_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram546_run box27686_5_gram546_left_eq box27686_5_gram546_right_eq box27686_5_gram547_checked box27686_5_gram548_checked

def box27686_5_gram542 : Tree 12 := .split 1 0x75a1 3 7 (71905870424373) box27686_5_gram543 box27686_5_gram546
private theorem box27686_5_gram542_checked : box27686_5_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram541_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram542_run box27686_5_gram542_left_eq box27686_5_gram542_right_eq box27686_5_gram543_checked box27686_5_gram546_checked

private def box27686_5_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram541_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_5_gram549_run0 : Option (Grid 12) := box27686_5_gram549_run0Rows.map Grid.ofRows
private theorem box27686_5_gram549_run0_eq : (box27686_5_gram541_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_5_gram549_run0 := by decide +kernel

private theorem box27686_5_gram549_run : box27686_5_gram541_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_5_gram549_run0 :=
  box27686_5_gram549_run0_eq

private def box27686_5_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram549_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram549_left : Option (Grid 12) := box27686_5_gram549_leftRows.map Grid.ofRows
private theorem box27686_5_gram549_left_eq : splitChild? row27686Orientation.signs box27686_5_gram549_run0 0 0 3 7 (71905870424373) false = box27686_5_gram549_left := by decide +kernel

private def box27686_5_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram549_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram549_right : Option (Grid 12) := box27686_5_gram549_rightRows.map Grid.ofRows
private theorem box27686_5_gram549_right_eq : splitChild? row27686Orientation.signs box27686_5_gram549_run0 0 0 3 7 (71905870424373) true = box27686_5_gram549_right := by decide +kernel

private def box27686_5_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram549_left.bind (run row27686Orientation.signs 32 0x768387636372763287a1768163876175817363728732763287a17681826163a861a581738732a671867163718261762161758273817387a186717621321061a5a62161a5a621213061a5a2738173a6537653635287a16320321052738173607287a1213032108173765387a1213063203210217360727032a3715371))).map Grid.toRows)
private def box27686_5_gram550_run0 : Option (Grid 12) := box27686_5_gram550_run0Rows.map Grid.ofRows
private theorem box27686_5_gram550_run0_eq : (box27686_5_gram549_left.bind (run row27686Orientation.signs 32 0x768387636372763287a1768163876175817363728732763287a17681826163a861a581738732a671867163718261762161758273817387a186717621321061a5a62161a5a621213061a5a2738173a6537653635287a16320321052738173607287a1213032108173765387a1213063203210217360727032a3715371)) = box27686_5_gram550_run0 := by decide +kernel

private def box27686_5_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram550_run0.bind (run row27686Orientation.signs 30 0x768387636372763287a1768163876175817363728732763287a17681826163a861a581738732a671867163718261762161758273817387a186717621))).map Grid.toRows)
private def box27686_5_gram550_run32 : Option (Grid 12) := box27686_5_gram550_run32Rows.map Grid.ofRows
private theorem box27686_5_gram550_run32_eq : (box27686_5_gram550_run0.bind (run row27686Orientation.signs 30 0x768387636372763287a1768163876175817363728732763287a17681826163a861a581738732a671867163718261762161758273817387a186717621)) = box27686_5_gram550_run32 := by decide +kernel

private theorem box27686_5_gram550_run : box27686_5_gram549_left.bind (run row27686Orientation.signs 62 0x768387636372763287a1768163876175817363728732763287a17681826163a861a581738732a671867163718261762161758273817387a186717621321061a5a62161a5a621213061a5a2738173a6537653635287a16320321052738173607287a1213032108173765387a1213063203210217360727032a3715371) = box27686_5_gram550_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x768387636372763287a1768163876175817363728732763287a17681826163a861a581738732a671867163718261762161758273817387a186717621321061a5a62161a5a621213061a5a2738173a6537653635287a16320321052738173607287a1213032108173765387a1213063203210217360727032a3715371 box27686_5_gram550_run0_eq (box27686_5_gram550_run32_eq)

def box27686_5_gram550 : Tree 12 := .close 62 0x768387636372763287a1768163876175817363728732763287a17681826163a861a581738732a671867163718261762161758273817387a186717621321061a5a62161a5a621213061a5a2738173a6537653635287a16320321052738173607287a1213032108173765387a1213063203210217360727032a3715371
private theorem box27686_5_gram550_checked : box27686_5_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram549_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram550_run (by decide +kernel)

private def box27686_5_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram549_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_5_gram551_run0 : Option (Grid 12) := box27686_5_gram551_run0Rows.map Grid.ofRows
private theorem box27686_5_gram551_run0_eq : (box27686_5_gram549_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_5_gram551_run0 := by decide +kernel

private theorem box27686_5_gram551_run : box27686_5_gram549_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_5_gram551_run0 :=
  box27686_5_gram551_run0_eq

private def box27686_5_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram551_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram551_left : Option (Grid 12) := box27686_5_gram551_leftRows.map Grid.ofRows
private theorem box27686_5_gram551_left_eq : splitChild? row27686Orientation.signs box27686_5_gram551_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram551_left := by decide +kernel

private def box27686_5_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram551_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram551_right : Option (Grid 12) := box27686_5_gram551_rightRows.map Grid.ofRows
private theorem box27686_5_gram551_right_eq : splitChild? row27686Orientation.signs box27686_5_gram551_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram551_right := by decide +kernel

private def box27686_5_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram551_left.bind (run row27686Orientation.signs 32 0x21b6b265b253b562b1626152b398b198b597b29752b6b2659174978387a1b78192a09840b198b597b297b18481939783917387a1b7819571847195419731903192a08490b198b184a974917481939783b1839173807387a1903184909840b3989174819397839173807387a1847190319840b794917481939783917387a18471917481939783917387a184a19840917481939783807387a19840917484938193a983978387a1403184a098408473a2735273817321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_5_gram552_run0 : Option (Grid 12) := box27686_5_gram552_run0Rows.map Grid.ofRows
private theorem box27686_5_gram552_run0_eq : (box27686_5_gram551_left.bind (run row27686Orientation.signs 32 0x21b6b265b253b562b1626152b398b198b597b29752b6b2659174978387a1b78192a09840b198b597b297b18481939783917387a1b7819571847195419731903192a08490b198b184a974917481939783b1839173807387a1903184909840b3989174819397839173807387a1847190319840b794917481939783917387a18471917481939783917387a184a19840917481939783807387a19840917484938193a983978387a1403184a098408473a2735273817321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031)) = box27686_5_gram552_run0 := by decide +kernel

private def box27686_5_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram552_run0.bind (run row27686Orientation.signs 32 0x21b6b265b253b562b1626152b398b198b597b29752b6b2659174978387a1b78192a09840b198b597b297b18481939783917387a1b7819571847195419731903192a08490b198b184a974917481939783b1839173807387a1903184909840b3989174819397839173807387a1847190319840b794917481939783917387a18471917481939783917387a184a19840917481939783807387a19840917484938193a983))).map Grid.toRows)
private def box27686_5_gram552_run32 : Option (Grid 12) := box27686_5_gram552_run32Rows.map Grid.ofRows
private theorem box27686_5_gram552_run32_eq : (box27686_5_gram552_run0.bind (run row27686Orientation.signs 32 0x21b6b265b253b562b1626152b398b198b597b29752b6b2659174978387a1b78192a09840b198b597b297b18481939783917387a1b7819571847195419731903192a08490b198b184a974917481939783b1839173807387a1903184909840b3989174819397839173807387a1847190319840b794917481939783917387a18471917481939783917387a184a19840917481939783807387a19840917484938193a983)) = box27686_5_gram552_run32 := by decide +kernel

private def box27686_5_gram552_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram552_run32.bind (run row27686Orientation.signs 32 0x21b6b265b253b562b1626152b398b198b597b29752b6b2659174978387a1b78192a09840b198b597b297b18481939783917387a1b7819571847195419731903192a08490b198b184a974917481939783b1839173807387a1903184909840b3989174))).map Grid.toRows)
private def box27686_5_gram552_run64 : Option (Grid 12) := box27686_5_gram552_run64Rows.map Grid.ofRows
private theorem box27686_5_gram552_run64_eq : (box27686_5_gram552_run32.bind (run row27686Orientation.signs 32 0x21b6b265b253b562b1626152b398b198b597b29752b6b2659174978387a1b78192a09840b198b597b297b18481939783917387a1b7819571847195419731903192a08490b198b184a974917481939783b1839173807387a1903184909840b3989174)) = box27686_5_gram552_run64 := by decide +kernel

private def box27686_5_gram552_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram552_run64.bind (run row27686Orientation.signs 17 0x21b6b265b253b562b1626152b398b198b597b29752b6b2659174978387a1b78192a0))).map Grid.toRows)
private def box27686_5_gram552_run96 : Option (Grid 12) := box27686_5_gram552_run96Rows.map Grid.ofRows
private theorem box27686_5_gram552_run96_eq : (box27686_5_gram552_run64.bind (run row27686Orientation.signs 17 0x21b6b265b253b562b1626152b398b198b597b29752b6b2659174978387a1b78192a0)) = box27686_5_gram552_run96 := by decide +kernel

private theorem box27686_5_gram552_run : box27686_5_gram551_left.bind (run row27686Orientation.signs 113 0x21b6b265b253b562b1626152b398b198b597b29752b6b2659174978387a1b78192a09840b198b597b297b18481939783917387a1b7819571847195419731903192a08490b198b184a974917481939783b1839173807387a1903184909840b3989174819397839173807387a1847190319840b794917481939783917387a18471917481939783917387a184a19840917481939783807387a19840917484938193a983978387a1403184a098408473a2735273817321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031) = box27686_5_gram552_run96 :=
  run_from_eq row27686Orientation.signs 32 81 0x21b6b265b253b562b1626152b398b198b597b29752b6b2659174978387a1b78192a09840b198b597b297b18481939783917387a1b7819571847195419731903192a08490b198b184a974917481939783b1839173807387a1903184909840b3989174819397839173807387a1847190319840b794917481939783917387a18471917481939783917387a184a19840917481939783807387a19840917484938193a983978387a1403184a098408473a2735273817321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031 box27686_5_gram552_run0_eq (run_from_eq row27686Orientation.signs 32 49 0x21b6b265b253b562b1626152b398b198b597b29752b6b2659174978387a1b78192a09840b198b597b297b18481939783917387a1b7819571847195419731903192a08490b198b184a974917481939783b1839173807387a1903184909840b3989174819397839173807387a1847190319840b794917481939783917387a18471917481939783917387a184a19840917481939783807387a19840917484938193a983 box27686_5_gram552_run32_eq (run_from_eq row27686Orientation.signs 32 17 0x21b6b265b253b562b1626152b398b198b597b29752b6b2659174978387a1b78192a09840b198b597b297b18481939783917387a1b7819571847195419731903192a08490b198b184a974917481939783b1839173807387a1903184909840b3989174 box27686_5_gram552_run64_eq (box27686_5_gram552_run96_eq)))

def box27686_5_gram552 : Tree 12 := .close 113 0x21b6b265b253b562b1626152b398b198b597b29752b6b2659174978387a1b78192a09840b198b597b297b18481939783917387a1b7819571847195419731903192a08490b198b184a974917481939783b1839173807387a1903184909840b3989174819397839173807387a1847190319840b794917481939783917387a18471917481939783917387a184a19840917481939783807387a19840917484938193a983978387a1403184a098408473a2735273817321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031
private theorem box27686_5_gram552_checked : box27686_5_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram551_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram552_run (by decide +kernel)

private def box27686_5_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram551_right.bind (run row27686Orientation.signs 32 0x218681736182873286718261862176216175827387a17621213061a58173a65376536352632032105273607287a15371213032108173217387a175a1a3717651))).map Grid.toRows)
private def box27686_5_gram553_run0 : Option (Grid 12) := box27686_5_gram553_run0Rows.map Grid.ofRows
private theorem box27686_5_gram553_run0_eq : (box27686_5_gram551_right.bind (run row27686Orientation.signs 32 0x218681736182873286718261862176216175827387a17621213061a58173a65376536352632032105273607287a15371213032108173217387a175a1a3717651)) = box27686_5_gram553_run0 := by decide +kernel

private theorem box27686_5_gram553_run : box27686_5_gram551_right.bind (run row27686Orientation.signs 32 0x218681736182873286718261862176216175827387a17621213061a58173a65376536352632032105273607287a15371213032108173217387a175a1a3717651) = box27686_5_gram553_run0 :=
  box27686_5_gram553_run0_eq

def box27686_5_gram553 : Tree 12 := .close 32 0x218681736182873286718261862176216175827387a17621213061a58173a65376536352632032105273607287a15371213032108173217387a175a1a3717651
private theorem box27686_5_gram553_checked : box27686_5_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram551_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram553_run (by decide +kernel)

def box27686_5_gram551 : Tree 12 := .split 1 0x9230 1 7 (-28078501083034) box27686_5_gram552 box27686_5_gram553
private theorem box27686_5_gram551_checked : box27686_5_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram549_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram551_run box27686_5_gram551_left_eq box27686_5_gram551_right_eq box27686_5_gram552_checked box27686_5_gram553_checked

def box27686_5_gram549 : Tree 12 := .split 1 0x75a1 3 7 (71905870424373) box27686_5_gram550 box27686_5_gram551
private theorem box27686_5_gram549_checked : box27686_5_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram541_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram549_run box27686_5_gram549_left_eq box27686_5_gram549_right_eq box27686_5_gram550_checked box27686_5_gram551_checked

def box27686_5_gram541 : Tree 12 := .split 7 0x3210217321303270a273a3717031 1 10 (87017731008459) box27686_5_gram542 box27686_5_gram549
private theorem box27686_5_gram541_checked : box27686_5_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram535_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram541_run box27686_5_gram541_left_eq box27686_5_gram541_right_eq box27686_5_gram542_checked box27686_5_gram549_checked

def box27686_5_gram535 : Tree 12 := .split 0 0x0 1 7 (-39866347068119) box27686_5_gram536 box27686_5_gram541
theorem box27686_5_gram535_checked : box27686_5_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram534_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram535_run box27686_5_gram535_left_eq box27686_5_gram535_right_eq box27686_5_gram536_checked box27686_5_gram541_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
