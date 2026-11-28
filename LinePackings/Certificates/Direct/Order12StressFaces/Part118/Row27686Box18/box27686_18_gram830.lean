module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram830_run : box27686_18_gram829_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram829_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram829_left

private def box27686_18_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram829_left 0 0 1 7 (-46314921535972) false).map Grid.toRows)
private def box27686_18_gram830_left : Option (Grid 12) := box27686_18_gram830_leftRows.map Grid.ofRows
private theorem box27686_18_gram830_left_eq : splitChild? row27686Orientation.signs box27686_18_gram829_left 0 0 1 7 (-46314921535972) false = box27686_18_gram830_left := by decide +kernel

private def box27686_18_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram829_left 0 0 1 7 (-46314921535972) true).map Grid.toRows)
private def box27686_18_gram830_right : Option (Grid 12) := box27686_18_gram830_rightRows.map Grid.ofRows
private theorem box27686_18_gram830_right_eq : splitChild? row27686Orientation.signs box27686_18_gram829_left 0 0 1 7 (-46314921535972) true = box27686_18_gram830_right := by decide +kernel

private def box27686_18_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram830_left.bind (run row27686Orientation.signs 24 0x8741849098108173807387a1408184718731903184909174819397839173981091749783983084a7807387a1a4717031))).map Grid.toRows)
private def box27686_18_gram831_run0 : Option (Grid 12) := box27686_18_gram831_run0Rows.map Grid.ofRows
private theorem box27686_18_gram831_run0_eq : (box27686_18_gram830_left.bind (run row27686Orientation.signs 24 0x8741849098108173807387a1408184718731903184909174819397839173981091749783983084a7807387a1a4717031)) = box27686_18_gram831_run0 := by decide +kernel

private theorem box27686_18_gram831_run : box27686_18_gram830_left.bind (run row27686Orientation.signs 24 0x8741849098108173807387a1408184718731903184909174819397839173981091749783983084a7807387a1a4717031) = box27686_18_gram831_run0 :=
  box27686_18_gram831_run0_eq

def box27686_18_gram831 : Tree 12 := .close 24 0x8741849098108173807387a1408184718731903184909174819397839173981091749783983084a7807387a1a4717031
private theorem box27686_18_gram831_checked : box27686_18_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram830_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram831_run (by decide +kernel)

private theorem box27686_18_gram832_run : box27686_18_gram830_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram830_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram830_right

private def box27686_18_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram830_right 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram832_left : Option (Grid 12) := box27686_18_gram832_leftRows.map Grid.ofRows
private theorem box27686_18_gram832_left_eq : splitChild? row27686Orientation.signs box27686_18_gram830_right 0 0 1 10 (46314921535971) false = box27686_18_gram832_left := by decide +kernel

private def box27686_18_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram830_right 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram832_right : Option (Grid 12) := box27686_18_gram832_rightRows.map Grid.ofRows
private theorem box27686_18_gram832_right_eq : splitChild? row27686Orientation.signs box27686_18_gram830_right 0 0 1 10 (46314921535971) true = box27686_18_gram832_right := by decide +kernel

private def box27686_18_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram832_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_18_gram833_run0 : Option (Grid 12) := box27686_18_gram833_run0Rows.map Grid.ofRows
private theorem box27686_18_gram833_run0_eq : (box27686_18_gram832_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_18_gram833_run0 := by decide +kernel

private theorem box27686_18_gram833_run : box27686_18_gram832_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_18_gram833_run0 :=
  box27686_18_gram833_run0_eq

private def box27686_18_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram833_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram833_left : Option (Grid 12) := box27686_18_gram833_leftRows.map Grid.ofRows
private theorem box27686_18_gram833_left_eq : splitChild? row27686Orientation.signs box27686_18_gram833_run0 0 0 3 7 (76300079227523) false = box27686_18_gram833_left := by decide +kernel

private def box27686_18_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram833_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram833_right : Option (Grid 12) := box27686_18_gram833_rightRows.map Grid.ofRows
private theorem box27686_18_gram833_right_eq : splitChild? row27686Orientation.signs box27686_18_gram833_run0 0 0 3 7 (76300079227523) true = box27686_18_gram833_right := by decide +kernel

private def box27686_18_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram833_left.bind (run row27686Orientation.signs 14 0x2130321084a79783983021308173217380737653637287a132707031))).map Grid.toRows)
private def box27686_18_gram834_run0 : Option (Grid 12) := box27686_18_gram834_run0Rows.map Grid.ofRows
private theorem box27686_18_gram834_run0_eq : (box27686_18_gram833_left.bind (run row27686Orientation.signs 14 0x2130321084a79783983021308173217380737653637287a132707031)) = box27686_18_gram834_run0 := by decide +kernel

private theorem box27686_18_gram834_run : box27686_18_gram833_left.bind (run row27686Orientation.signs 14 0x2130321084a79783983021308173217380737653637287a132707031) = box27686_18_gram834_run0 :=
  box27686_18_gram834_run0_eq

private def box27686_18_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram834_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram834_left : Option (Grid 12) := box27686_18_gram834_leftRows.map Grid.ofRows
private theorem box27686_18_gram834_left_eq : splitChild? row27686Orientation.signs box27686_18_gram834_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram834_left := by decide +kernel

private def box27686_18_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram834_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram834_right : Option (Grid 12) := box27686_18_gram834_rightRows.map Grid.ofRows
private theorem box27686_18_gram834_right_eq : splitChild? row27686Orientation.signs box27686_18_gram834_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram834_right := by decide +kernel

private def box27686_18_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram834_left.bind (run row27686Orientation.signs 12 0x81948193918384718490981091749173817387a184a1a471))).map Grid.toRows)
private def box27686_18_gram835_run0 : Option (Grid 12) := box27686_18_gram835_run0Rows.map Grid.ofRows
private theorem box27686_18_gram835_run0_eq : (box27686_18_gram834_left.bind (run row27686Orientation.signs 12 0x81948193918384718490981091749173817387a184a1a471)) = box27686_18_gram835_run0 := by decide +kernel

private theorem box27686_18_gram835_run : box27686_18_gram834_left.bind (run row27686Orientation.signs 12 0x81948193918384718490981091749173817387a184a1a471) = box27686_18_gram835_run0 :=
  box27686_18_gram835_run0_eq

def box27686_18_gram835 : Tree 12 := .close 12 0x81948193918384718490981091749173817387a184a1a471
private theorem box27686_18_gram835_checked : box27686_18_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram834_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram835_run (by decide +kernel)

private def box27686_18_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram834_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b2855263b253638782b6b5865286b27686738573827363727632b78132106387b1846372763287a1854184902130321063a863724081a6719840864021303210618764a5b783b18381738073a6537653637287a184a154715371849021303210b3a884a7527381732173807376536372607287a175a1a471a37153714071754170313210))).map Grid.toRows)
private def box27686_18_gram836_run0 : Option (Grid 12) := box27686_18_gram836_run0Rows.map Grid.ofRows
private theorem box27686_18_gram836_run0_eq : (box27686_18_gram834_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b2855263b253638782b6b5865286b27686738573827363727632b78132106387b1846372763287a1854184902130321063a863724081a6719840864021303210618764a5b783b18381738073a6537653637287a184a154715371849021303210b3a884a7527381732173807376536372607287a175a1a471a37153714071754170313210)) = box27686_18_gram836_run0 := by decide +kernel

private def box27686_18_gram836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram836_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6b2855263b253638782b6b5865286b27686738573827363727632b78132106387b1846372763287a1854184902130321063a863724081a6719840864021303210618764a5))).map Grid.toRows)
private def box27686_18_gram836_run32 : Option (Grid 12) := box27686_18_gram836_run32Rows.map Grid.ofRows
private theorem box27686_18_gram836_run32_eq : (box27686_18_gram836_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6b2855263b253638782b6b5865286b27686738573827363727632b78132106387b1846372763287a1854184902130321063a863724081a6719840864021303210618764a5)) = box27686_18_gram836_run32 := by decide +kernel

private def box27686_18_gram836_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram836_run32.bind (run row27686Orientation.signs 6 0x32103287218782b6b2855263))).map Grid.toRows)
private def box27686_18_gram836_run64 : Option (Grid 12) := box27686_18_gram836_run64Rows.map Grid.ofRows
private theorem box27686_18_gram836_run64_eq : (box27686_18_gram836_run32.bind (run row27686Orientation.signs 6 0x32103287218782b6b2855263)) = box27686_18_gram836_run64 := by decide +kernel

private theorem box27686_18_gram836_run : box27686_18_gram834_right.bind (run row27686Orientation.signs 70 0x32103287218782b6b2855263b253638782b6b5865286b27686738573827363727632b78132106387b1846372763287a1854184902130321063a863724081a6719840864021303210618764a5b783b18381738073a6537653637287a184a154715371849021303210b3a884a7527381732173807376536372607287a175a1a471a37153714071754170313210) = box27686_18_gram836_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x32103287218782b6b2855263b253638782b6b5865286b27686738573827363727632b78132106387b1846372763287a1854184902130321063a863724081a6719840864021303210618764a5b783b18381738073a6537653637287a184a154715371849021303210b3a884a7527381732173807376536372607287a175a1a471a37153714071754170313210 box27686_18_gram836_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x32103287218782b6b2855263b253638782b6b5865286b27686738573827363727632b78132106387b1846372763287a1854184902130321063a863724081a6719840864021303210618764a5 box27686_18_gram836_run32_eq (box27686_18_gram836_run64_eq))

def box27686_18_gram836 : Tree 12 := .close 70 0x32103287218782b6b2855263b253638782b6b5865286b27686738573827363727632b78132106387b1846372763287a1854184902130321063a863724081a6719840864021303210618764a5b783b18381738073a6537653637287a184a154715371849021303210b3a884a7527381732173807376536372607287a175a1a471a37153714071754170313210
private theorem box27686_18_gram836_checked : box27686_18_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram834_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram836_run (by decide +kernel)

def box27686_18_gram834 : Tree 12 := .split 14 0x2130321084a79783983021308173217380737653637287a132707031 1 7 (-34816164198943) box27686_18_gram835 box27686_18_gram836
private theorem box27686_18_gram834_checked : box27686_18_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram833_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram834_run box27686_18_gram834_left_eq box27686_18_gram834_right_eq box27686_18_gram835_checked box27686_18_gram836_checked

private def box27686_18_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram833_right.bind (run row27686Orientation.signs 7 0x983080737653637287a132707031))).map Grid.toRows)
private def box27686_18_gram837_run0 : Option (Grid 12) := box27686_18_gram837_run0Rows.map Grid.ofRows
private theorem box27686_18_gram837_run0_eq : (box27686_18_gram833_right.bind (run row27686Orientation.signs 7 0x983080737653637287a132707031)) = box27686_18_gram837_run0 := by decide +kernel

private theorem box27686_18_gram837_run : box27686_18_gram833_right.bind (run row27686Orientation.signs 7 0x983080737653637287a132707031) = box27686_18_gram837_run0 :=
  box27686_18_gram837_run0_eq

private def box27686_18_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram837_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram837_left : Option (Grid 12) := box27686_18_gram837_leftRows.map Grid.ofRows
private theorem box27686_18_gram837_left_eq : splitChild? row27686Orientation.signs box27686_18_gram837_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram837_left := by decide +kernel

private def box27686_18_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram837_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram837_right : Option (Grid 12) := box27686_18_gram837_rightRows.map Grid.ofRows
private theorem box27686_18_gram837_right_eq : splitChild? row27686Orientation.signs box27686_18_gram837_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram837_right := by decide +kernel

private def box27686_18_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram837_left.bind (run row27686Orientation.signs 15 0x987197417194917481939783918391809810917497838173807387a17031))).map Grid.toRows)
private def box27686_18_gram838_run0 : Option (Grid 12) := box27686_18_gram838_run0Rows.map Grid.ofRows
private theorem box27686_18_gram838_run0_eq : (box27686_18_gram837_left.bind (run row27686Orientation.signs 15 0x987197417194917481939783918391809810917497838173807387a17031)) = box27686_18_gram838_run0 := by decide +kernel

private theorem box27686_18_gram838_run : box27686_18_gram837_left.bind (run row27686Orientation.signs 15 0x987197417194917481939783918391809810917497838173807387a17031) = box27686_18_gram838_run0 :=
  box27686_18_gram838_run0_eq

def box27686_18_gram838 : Tree 12 := .close 15 0x987197417194917481939783918391809810917497838173807387a17031
private theorem box27686_18_gram838_checked : box27686_18_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram837_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram838_run (by decide +kernel)

private def box27686_18_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram837_right.bind (run row27686Orientation.signs 27 0x7653637060877653849063706087847381738073765387a1637076535371327063203210b3a881732173607275a1a371407175417031))).map Grid.toRows)
private def box27686_18_gram839_run0 : Option (Grid 12) := box27686_18_gram839_run0Rows.map Grid.ofRows
private theorem box27686_18_gram839_run0_eq : (box27686_18_gram837_right.bind (run row27686Orientation.signs 27 0x7653637060877653849063706087847381738073765387a1637076535371327063203210b3a881732173607275a1a371407175417031)) = box27686_18_gram839_run0 := by decide +kernel

private theorem box27686_18_gram839_run : box27686_18_gram837_right.bind (run row27686Orientation.signs 27 0x7653637060877653849063706087847381738073765387a1637076535371327063203210b3a881732173607275a1a371407175417031) = box27686_18_gram839_run0 :=
  box27686_18_gram839_run0_eq

private def box27686_18_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram839_run0 0 0 1 10 (34816164198942) false).map Grid.toRows)
private def box27686_18_gram839_left : Option (Grid 12) := box27686_18_gram839_leftRows.map Grid.ofRows
private theorem box27686_18_gram839_left_eq : splitChild? row27686Orientation.signs box27686_18_gram839_run0 0 0 1 10 (34816164198942) false = box27686_18_gram839_left := by decide +kernel

private def box27686_18_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram839_run0 0 0 1 10 (34816164198942) true).map Grid.toRows)
private def box27686_18_gram839_right : Option (Grid 12) := box27686_18_gram839_rightRows.map Grid.ofRows
private theorem box27686_18_gram839_right_eq : splitChild? row27686Orientation.signs box27686_18_gram839_run0 0 0 1 10 (34816164198942) true = box27686_18_gram839_right := by decide +kernel

private def box27686_18_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram839_left.bind (run row27686Orientation.signs 32 0x82b6b2858574b253864086b996b8b58664a5857382735273a6534081537184906370984096408640608764a58073a653765387a175a184a154a1a471a371a4516370))).map Grid.toRows)
private def box27686_18_gram840_run0 : Option (Grid 12) := box27686_18_gram840_run0Rows.map Grid.ofRows
private theorem box27686_18_gram840_run0_eq : (box27686_18_gram839_left.bind (run row27686Orientation.signs 32 0x82b6b2858574b253864086b996b8b58664a5857382735273a6534081537184906370984096408640608764a58073a653765387a175a184a154a1a471a371a4516370)) = box27686_18_gram840_run0 := by decide +kernel

private def box27686_18_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram840_run0.bind (run row27686Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box27686_18_gram840_run32 : Option (Grid 12) := box27686_18_gram840_run32Rows.map Grid.ofRows
private theorem box27686_18_gram840_run32_eq : (box27686_18_gram840_run0.bind (run row27686Orientation.signs 1 0x82b6)) = box27686_18_gram840_run32 := by decide +kernel

private theorem box27686_18_gram840_run : box27686_18_gram839_left.bind (run row27686Orientation.signs 33 0x82b6b2858574b253864086b996b8b58664a5857382735273a6534081537184906370984096408640608764a58073a653765387a175a184a154a1a471a371a4516370) = box27686_18_gram840_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x82b6b2858574b253864086b996b8b58664a5857382735273a6534081537184906370984096408640608764a58073a653765387a175a184a154a1a471a371a4516370 box27686_18_gram840_run0_eq (box27686_18_gram840_run32_eq)

def box27686_18_gram840 : Tree 12 := .close 33 0x82b6b2858574b253864086b996b8b58664a5857382735273a6534081537184906370984096408640608764a58073a653765387a175a184a154a1a471a371a4516370
private theorem box27686_18_gram840_checked : box27686_18_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram839_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram840_run (by decide +kernel)

private def box27686_18_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram839_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b285b2532180864082b6b5865286b25385a184906490864096b86087b58664a5857382735273a65376534081857154715371637098408640608764a581738073a653765387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram841_run0 : Option (Grid 12) := box27686_18_gram841_run0Rows.map Grid.ofRows
private theorem box27686_18_gram841_run0_eq : (box27686_18_gram839_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b285b2532180864082b6b5865286b25385a184906490864096b86087b58664a5857382735273a65376534081857154715371637098408640608764a581738073a653765387a175a184a154a1a471a371)) = box27686_18_gram841_run0 := by decide +kernel

private def box27686_18_gram841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram841_run0.bind (run row27686Orientation.signs 12 0x32103287218782b6b285b2532180864082b6b5865286b253))).map Grid.toRows)
private def box27686_18_gram841_run32 : Option (Grid 12) := box27686_18_gram841_run32Rows.map Grid.ofRows
private theorem box27686_18_gram841_run32_eq : (box27686_18_gram841_run0.bind (run row27686Orientation.signs 12 0x32103287218782b6b285b2532180864082b6b5865286b253)) = box27686_18_gram841_run32 := by decide +kernel

private theorem box27686_18_gram841_run : box27686_18_gram839_right.bind (run row27686Orientation.signs 44 0x32103287218782b6b285b2532180864082b6b5865286b25385a184906490864096b86087b58664a5857382735273a65376534081857154715371637098408640608764a581738073a653765387a175a184a154a1a471a371) = box27686_18_gram841_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x32103287218782b6b285b2532180864082b6b5865286b25385a184906490864096b86087b58664a5857382735273a65376534081857154715371637098408640608764a581738073a653765387a175a184a154a1a471a371 box27686_18_gram841_run0_eq (box27686_18_gram841_run32_eq)

def box27686_18_gram841 : Tree 12 := .close 44 0x32103287218782b6b285b2532180864082b6b5865286b25385a184906490864096b86087b58664a5857382735273a65376534081857154715371637098408640608764a581738073a653765387a175a184a154a1a471a371
private theorem box27686_18_gram841_checked : box27686_18_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram839_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram841_run (by decide +kernel)

def box27686_18_gram839 : Tree 12 := .split 27 0x7653637060877653849063706087847381738073765387a1637076535371327063203210b3a881732173607275a1a371407175417031 1 10 (34816164198942) box27686_18_gram840 box27686_18_gram841
private theorem box27686_18_gram839_checked : box27686_18_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram837_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram839_run box27686_18_gram839_left_eq box27686_18_gram839_right_eq box27686_18_gram840_checked box27686_18_gram841_checked

def box27686_18_gram837 : Tree 12 := .split 7 0x983080737653637287a132707031 1 7 (-34816164198943) box27686_18_gram838 box27686_18_gram839
private theorem box27686_18_gram837_checked : box27686_18_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram833_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram837_run box27686_18_gram837_left_eq box27686_18_gram837_right_eq box27686_18_gram838_checked box27686_18_gram839_checked

def box27686_18_gram833 : Tree 12 := .split 2 0x75a1a471 3 7 (76300079227523) box27686_18_gram834 box27686_18_gram837
private theorem box27686_18_gram833_checked : box27686_18_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram832_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram833_run box27686_18_gram833_left_eq box27686_18_gram833_right_eq box27686_18_gram834_checked box27686_18_gram837_checked

private def box27686_18_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram832_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_18_gram842_run0 : Option (Grid 12) := box27686_18_gram842_run0Rows.map Grid.ofRows
private theorem box27686_18_gram842_run0_eq : (box27686_18_gram832_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_18_gram842_run0 := by decide +kernel

private theorem box27686_18_gram842_run : box27686_18_gram832_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_18_gram842_run0 :=
  box27686_18_gram842_run0_eq

private def box27686_18_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram842_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram842_left : Option (Grid 12) := box27686_18_gram842_leftRows.map Grid.ofRows
private theorem box27686_18_gram842_left_eq : splitChild? row27686Orientation.signs box27686_18_gram842_run0 0 0 3 7 (76300079227523) false = box27686_18_gram842_left := by decide +kernel

private def box27686_18_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram842_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram842_right : Option (Grid 12) := box27686_18_gram842_rightRows.map Grid.ofRows
private theorem box27686_18_gram842_right_eq : splitChild? row27686Orientation.signs box27686_18_gram842_run0 0 0 3 7 (76300079227523) true = box27686_18_gram842_right := by decide +kernel

private def box27686_18_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram842_left.bind (run row27686Orientation.signs 9 0x2130978398302173807387a1327081737031))).map Grid.toRows)
private def box27686_18_gram843_run0 : Option (Grid 12) := box27686_18_gram843_run0Rows.map Grid.ofRows
private theorem box27686_18_gram843_run0_eq : (box27686_18_gram842_left.bind (run row27686Orientation.signs 9 0x2130978398302173807387a1327081737031)) = box27686_18_gram843_run0 := by decide +kernel

private theorem box27686_18_gram843_run : box27686_18_gram842_left.bind (run row27686Orientation.signs 9 0x2130978398302173807387a1327081737031) = box27686_18_gram843_run0 :=
  box27686_18_gram843_run0_eq

private def box27686_18_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram843_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram843_left : Option (Grid 12) := box27686_18_gram843_leftRows.map Grid.ofRows
private theorem box27686_18_gram843_left_eq : splitChild? row27686Orientation.signs box27686_18_gram843_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram843_left := by decide +kernel

private def box27686_18_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram843_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram843_right : Option (Grid 12) := box27686_18_gram843_rightRows.map Grid.ofRows
private theorem box27686_18_gram843_right_eq : splitChild? row27686Orientation.signs box27686_18_gram843_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram843_right := by decide +kernel

private def box27686_18_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram843_left.bind (run row27686Orientation.signs 25 0x81748493817387a1438184714371873184907194819397839183817387a198719731917481939783817387a1987191749173))).map Grid.toRows)
private def box27686_18_gram844_run0 : Option (Grid 12) := box27686_18_gram844_run0Rows.map Grid.ofRows
private theorem box27686_18_gram844_run0_eq : (box27686_18_gram843_left.bind (run row27686Orientation.signs 25 0x81748493817387a1438184714371873184907194819397839183817387a198719731917481939783817387a1987191749173)) = box27686_18_gram844_run0 := by decide +kernel

private theorem box27686_18_gram844_run : box27686_18_gram843_left.bind (run row27686Orientation.signs 25 0x81748493817387a1438184714371873184907194819397839183817387a198719731917481939783817387a1987191749173) = box27686_18_gram844_run0 :=
  box27686_18_gram844_run0_eq

def box27686_18_gram844 : Tree 12 := .close 25 0x81748493817387a1438184714371873184907194819397839183817387a198719731917481939783817387a1987191749173
private theorem box27686_18_gram844_checked : box27686_18_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram843_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram844_run (by decide +kernel)

private def box27686_18_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram843_right.bind (run row27686Orientation.signs 16 0x8471321087a1213063203210857153712130321081732173607275a170313210))).map Grid.toRows)
private def box27686_18_gram845_run0 : Option (Grid 12) := box27686_18_gram845_run0Rows.map Grid.ofRows
private theorem box27686_18_gram845_run0_eq : (box27686_18_gram843_right.bind (run row27686Orientation.signs 16 0x8471321087a1213063203210857153712130321081732173607275a170313210)) = box27686_18_gram845_run0 := by decide +kernel

private theorem box27686_18_gram845_run : box27686_18_gram843_right.bind (run row27686Orientation.signs 16 0x8471321087a1213063203210857153712130321081732173607275a170313210) = box27686_18_gram845_run0 :=
  box27686_18_gram845_run0_eq

private def box27686_18_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram845_run0 0 0 1 10 (57813678873000) false).map Grid.toRows)
private def box27686_18_gram845_left : Option (Grid 12) := box27686_18_gram845_leftRows.map Grid.ofRows
private theorem box27686_18_gram845_left_eq : splitChild? row27686Orientation.signs box27686_18_gram845_run0 0 0 1 10 (57813678873000) false = box27686_18_gram845_left := by decide +kernel

private def box27686_18_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram845_run0 0 0 1 10 (57813678873000) true).map Grid.toRows)
private def box27686_18_gram845_right : Option (Grid 12) := box27686_18_gram845_rightRows.map Grid.ofRows
private theorem box27686_18_gram845_right_eq : splitChild? row27686Orientation.signs box27686_18_gram845_run0 0 0 1 10 (57813678873000) true = box27686_18_gram845_right := by decide +kernel

private def box27686_18_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram845_left.bind (run row27686Orientation.signs 32 0x98b696749783763286716451984096b86387618761758673763287a14081984063a88673a6536352763284a154716371537161a5a6858573527381738073765387a185a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram846_run0 : Option (Grid 12) := box27686_18_gram846_run0Rows.map Grid.ofRows
private theorem box27686_18_gram846_run0_eq : (box27686_18_gram845_left.bind (run row27686Orientation.signs 32 0x98b696749783763286716451984096b86387618761758673763287a14081984063a88673a6536352763284a154716371537161a5a6858573527381738073765387a185a175a1a471a371)) = box27686_18_gram846_run0 := by decide +kernel

private def box27686_18_gram846_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram846_run0.bind (run row27686Orientation.signs 5 0x98b69674978376328671))).map Grid.toRows)
private def box27686_18_gram846_run32 : Option (Grid 12) := box27686_18_gram846_run32Rows.map Grid.ofRows
private theorem box27686_18_gram846_run32_eq : (box27686_18_gram846_run0.bind (run row27686Orientation.signs 5 0x98b69674978376328671)) = box27686_18_gram846_run32 := by decide +kernel

private theorem box27686_18_gram846_run : box27686_18_gram845_left.bind (run row27686Orientation.signs 37 0x98b696749783763286716451984096b86387618761758673763287a14081984063a88673a6536352763284a154716371537161a5a6858573527381738073765387a185a175a1a471a371) = box27686_18_gram846_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b696749783763286716451984096b86387618761758673763287a14081984063a88673a6536352763284a154716371537161a5a6858573527381738073765387a185a175a1a471a371 box27686_18_gram846_run0_eq (box27686_18_gram846_run32_eq)

def box27686_18_gram846 : Tree 12 := .close 37 0x98b696749783763286716451984096b86387618761758673763287a14081984063a88673a6536352763284a154716371537161a5a6858573527381738073765387a185a175a1a471a371
private theorem box27686_18_gram846_checked : box27686_18_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram845_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram846_run (by decide +kernel)

private def box27686_18_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram845_right.bind (run row27686Orientation.signs 28 0x85628261618752868576617586736352763263a8528686a5a6858573827352738173a6537653635287a185a153715273817387a175a1a371))).map Grid.toRows)
private def box27686_18_gram847_run0 : Option (Grid 12) := box27686_18_gram847_run0Rows.map Grid.ofRows
private theorem box27686_18_gram847_run0_eq : (box27686_18_gram845_right.bind (run row27686Orientation.signs 28 0x85628261618752868576617586736352763263a8528686a5a6858573827352738173a6537653635287a185a153715273817387a175a1a371)) = box27686_18_gram847_run0 := by decide +kernel

private theorem box27686_18_gram847_run : box27686_18_gram845_right.bind (run row27686Orientation.signs 28 0x85628261618752868576617586736352763263a8528686a5a6858573827352738173a6537653635287a185a153715273817387a175a1a371) = box27686_18_gram847_run0 :=
  box27686_18_gram847_run0_eq

def box27686_18_gram847 : Tree 12 := .close 28 0x85628261618752868576617586736352763263a8528686a5a6858573827352738173a6537653635287a185a153715273817387a175a1a371
private theorem box27686_18_gram847_checked : box27686_18_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram845_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram847_run (by decide +kernel)

def box27686_18_gram845 : Tree 12 := .split 16 0x8471321087a1213063203210857153712130321081732173607275a170313210 1 10 (57813678873000) box27686_18_gram846 box27686_18_gram847
private theorem box27686_18_gram845_checked : box27686_18_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram843_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram845_run box27686_18_gram845_left_eq box27686_18_gram845_right_eq box27686_18_gram846_checked box27686_18_gram847_checked

def box27686_18_gram843 : Tree 12 := .split 9 0x2130978398302173807387a1327081737031 1 7 (-34816164198943) box27686_18_gram844 box27686_18_gram845
private theorem box27686_18_gram843_checked : box27686_18_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram842_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram843_run box27686_18_gram843_left_eq box27686_18_gram843_right_eq box27686_18_gram844_checked box27686_18_gram845_checked

private def box27686_18_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram842_right.bind (run row27686Orientation.signs 8 0x63729783765363723270983080737031))).map Grid.toRows)
private def box27686_18_gram848_run0 : Option (Grid 12) := box27686_18_gram848_run0Rows.map Grid.ofRows
private theorem box27686_18_gram848_run0_eq : (box27686_18_gram842_right.bind (run row27686Orientation.signs 8 0x63729783765363723270983080737031)) = box27686_18_gram848_run0 := by decide +kernel

private theorem box27686_18_gram848_run : box27686_18_gram842_right.bind (run row27686Orientation.signs 8 0x63729783765363723270983080737031) = box27686_18_gram848_run0 :=
  box27686_18_gram848_run0_eq

private def box27686_18_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram848_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram848_left : Option (Grid 12) := box27686_18_gram848_leftRows.map Grid.ofRows
private theorem box27686_18_gram848_left_eq : splitChild? row27686Orientation.signs box27686_18_gram848_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram848_left := by decide +kernel

private def box27686_18_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram848_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram848_right : Option (Grid 12) := box27686_18_gram848_rightRows.map Grid.ofRows
private theorem box27686_18_gram848_right_eq : splitChild? row27686Orientation.signs box27686_18_gram848_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram848_right := by decide +kernel

private def box27686_18_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram848_left.bind (run row27686Orientation.signs 20 0x9871974171949174819397839183817387a1987197318731917481939783981091749173817387a1))).map Grid.toRows)
private def box27686_18_gram849_run0 : Option (Grid 12) := box27686_18_gram849_run0Rows.map Grid.ofRows
private theorem box27686_18_gram849_run0_eq : (box27686_18_gram848_left.bind (run row27686Orientation.signs 20 0x9871974171949174819397839183817387a1987197318731917481939783981091749173817387a1)) = box27686_18_gram849_run0 := by decide +kernel

private theorem box27686_18_gram849_run : box27686_18_gram848_left.bind (run row27686Orientation.signs 20 0x9871974171949174819397839183817387a1987197318731917481939783981091749173817387a1) = box27686_18_gram849_run0 :=
  box27686_18_gram849_run0_eq

def box27686_18_gram849 : Tree 12 := .close 20 0x9871974171949174819397839183817387a1987197318731917481939783981091749173817387a1
private theorem box27686_18_gram849_checked : box27686_18_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram848_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram849_run (by decide +kernel)

private def box27686_18_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram848_right.bind (run row27686Orientation.signs 9 0x8173607243903270765375a1537140717031))).map Grid.toRows)
private def box27686_18_gram850_run0 : Option (Grid 12) := box27686_18_gram850_run0Rows.map Grid.ofRows
private theorem box27686_18_gram850_run0_eq : (box27686_18_gram848_right.bind (run row27686Orientation.signs 9 0x8173607243903270765375a1537140717031)) = box27686_18_gram850_run0 := by decide +kernel

private theorem box27686_18_gram850_run : box27686_18_gram848_right.bind (run row27686Orientation.signs 9 0x8173607243903270765375a1537140717031) = box27686_18_gram850_run0 :=
  box27686_18_gram850_run0_eq

private def box27686_18_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram850_run0 0 0 1 10 (57813678873000) false).map Grid.toRows)
private def box27686_18_gram850_left : Option (Grid 12) := box27686_18_gram850_leftRows.map Grid.ofRows
private theorem box27686_18_gram850_left_eq : splitChild? row27686Orientation.signs box27686_18_gram850_run0 0 0 1 10 (57813678873000) false = box27686_18_gram850_left := by decide +kernel

private def box27686_18_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram850_run0 0 0 1 10 (57813678873000) true).map Grid.toRows)
private def box27686_18_gram850_right : Option (Grid 12) := box27686_18_gram850_rightRows.map Grid.ofRows
private theorem box27686_18_gram850_right_eq : splitChild? row27686Orientation.signs box27686_18_gram850_run0 0 0 1 10 (57813678873000) true = box27686_18_gram850_right := by decide +kernel

private def box27686_18_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram850_left.bind (run row27686Orientation.signs 32 0x98b686719840964096b86487608764a5a6856175857381738073763285a184a14081a67186716471637163876187617576326387763287a18490637098406387608761a576328490637063a86087a6537632637063a8a6537632637063a88173a6536372763287a1864063a864a5a685857381738073a653765387a185a184a140816370864064a581738073a6537653637287a184a15471537164518490983061758573847381738073765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram851_run0 : Option (Grid 12) := box27686_18_gram851_run0Rows.map Grid.ofRows
private theorem box27686_18_gram851_run0_eq : (box27686_18_gram850_left.bind (run row27686Orientation.signs 32 0x98b686719840964096b86487608764a5a6856175857381738073763285a184a14081a67186716471637163876187617576326387763287a18490637098406387608761a576328490637063a86087a6537632637063a8a6537632637063a88173a6536372763287a1864063a864a5a685857381738073a653765387a185a184a140816370864064a581738073a6537653637287a184a15471537164518490983061758573847381738073765387a175a154a1a471a371)) = box27686_18_gram851_run0 := by decide +kernel

private def box27686_18_gram851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram851_run0.bind (run row27686Orientation.signs 32 0x98b686719840964096b86487608764a5a6856175857381738073763285a184a14081a67186716471637163876187617576326387763287a18490637098406387608761a576328490637063a86087a6537632637063a8a6537632637063a88173a6536372763287a1864063a864a5a685857381738073))).map Grid.toRows)
private def box27686_18_gram851_run32 : Option (Grid 12) := box27686_18_gram851_run32Rows.map Grid.ofRows
private theorem box27686_18_gram851_run32_eq : (box27686_18_gram851_run0.bind (run row27686Orientation.signs 32 0x98b686719840964096b86487608764a5a6856175857381738073763285a184a14081a67186716471637163876187617576326387763287a18490637098406387608761a576328490637063a86087a6537632637063a8a6537632637063a88173a6536372763287a1864063a864a5a685857381738073)) = box27686_18_gram851_run32 := by decide +kernel

private def box27686_18_gram851_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram851_run32.bind (run row27686Orientation.signs 27 0x98b686719840964096b86487608764a5a6856175857381738073763285a184a14081a671867164716371638761876175763263877632))).map Grid.toRows)
private def box27686_18_gram851_run64 : Option (Grid 12) := box27686_18_gram851_run64Rows.map Grid.ofRows
private theorem box27686_18_gram851_run64_eq : (box27686_18_gram851_run32.bind (run row27686Orientation.signs 27 0x98b686719840964096b86487608764a5a6856175857381738073763285a184a14081a671867164716371638761876175763263877632)) = box27686_18_gram851_run64 := by decide +kernel

private theorem box27686_18_gram851_run : box27686_18_gram850_left.bind (run row27686Orientation.signs 91 0x98b686719840964096b86487608764a5a6856175857381738073763285a184a14081a67186716471637163876187617576326387763287a18490637098406387608761a576328490637063a86087a6537632637063a8a6537632637063a88173a6536372763287a1864063a864a5a685857381738073a653765387a185a184a140816370864064a581738073a6537653637287a184a15471537164518490983061758573847381738073765387a175a154a1a471a371) = box27686_18_gram851_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x98b686719840964096b86487608764a5a6856175857381738073763285a184a14081a67186716471637163876187617576326387763287a18490637098406387608761a576328490637063a86087a6537632637063a8a6537632637063a88173a6536372763287a1864063a864a5a685857381738073a653765387a185a184a140816370864064a581738073a6537653637287a184a15471537164518490983061758573847381738073765387a175a154a1a471a371 box27686_18_gram851_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x98b686719840964096b86487608764a5a6856175857381738073763285a184a14081a67186716471637163876187617576326387763287a18490637098406387608761a576328490637063a86087a6537632637063a8a6537632637063a88173a6536372763287a1864063a864a5a685857381738073 box27686_18_gram851_run32_eq (box27686_18_gram851_run64_eq))

def box27686_18_gram851 : Tree 12 := .close 91 0x98b686719840964096b86487608764a5a6856175857381738073763285a184a14081a67186716471637163876187617576326387763287a18490637098406387608761a576328490637063a86087a6537632637063a8a6537632637063a88173a6536372763287a1864063a864a5a685857381738073a653765387a185a184a140816370864064a581738073a6537653637287a184a15471537164518490983061758573847381738073765387a175a154a1a471a371
private theorem box27686_18_gram851_checked : box27686_18_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram850_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram851_run (by decide +kernel)

private def box27686_18_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram850_right.bind (run row27686Orientation.signs 14 0x9783857352738173637287a15471537184a78173765387a175a1a471))).map Grid.toRows)
private def box27686_18_gram852_run0 : Option (Grid 12) := box27686_18_gram852_run0Rows.map Grid.ofRows
private theorem box27686_18_gram852_run0_eq : (box27686_18_gram850_right.bind (run row27686Orientation.signs 14 0x9783857352738173637287a15471537184a78173765387a175a1a471)) = box27686_18_gram852_run0 := by decide +kernel

private theorem box27686_18_gram852_run : box27686_18_gram850_right.bind (run row27686Orientation.signs 14 0x9783857352738173637287a15471537184a78173765387a175a1a471) = box27686_18_gram852_run0 :=
  box27686_18_gram852_run0_eq

private def box27686_18_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram852_run0 0 0 3 7 (82254508546925) false).map Grid.toRows)
private def box27686_18_gram852_left : Option (Grid 12) := box27686_18_gram852_leftRows.map Grid.ofRows
private theorem box27686_18_gram852_left_eq : splitChild? row27686Orientation.signs box27686_18_gram852_run0 0 0 3 7 (82254508546925) false = box27686_18_gram852_left := by decide +kernel

private def box27686_18_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram852_run0 0 0 3 7 (82254508546925) true).map Grid.toRows)
private def box27686_18_gram852_right : Option (Grid 12) := box27686_18_gram852_rightRows.map Grid.ofRows
private theorem box27686_18_gram852_right_eq : splitChild? row27686Orientation.signs box27686_18_gram852_run0 0 0 3 7 (82254508546925) true = box27686_18_gram852_right := by decide +kernel

private def box27686_18_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram852_left.bind (run row27686Orientation.signs 23 0x70627681608161876175763287a163a886a5a685857381738073a653635287a185a1327052738173a37153717031))).map Grid.toRows)
private def box27686_18_gram853_run0 : Option (Grid 12) := box27686_18_gram853_run0Rows.map Grid.ofRows
private theorem box27686_18_gram853_run0_eq : (box27686_18_gram852_left.bind (run row27686Orientation.signs 23 0x70627681608161876175763287a163a886a5a685857381738073a653635287a185a1327052738173a37153717031)) = box27686_18_gram853_run0 := by decide +kernel

private theorem box27686_18_gram853_run : box27686_18_gram852_left.bind (run row27686Orientation.signs 23 0x70627681608161876175763287a163a886a5a685857381738073a653635287a185a1327052738173a37153717031) = box27686_18_gram853_run0 :=
  box27686_18_gram853_run0_eq

def box27686_18_gram853 : Tree 12 := .close 23 0x70627681608161876175763287a163a886a5a685857381738073a653635287a185a1327052738173a37153717031
private theorem box27686_18_gram853_checked : box27686_18_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram852_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram853_run (by decide +kernel)

private def box27686_18_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram852_right.bind (run row27686Orientation.signs 32 0x98b686739653635276329541984096b863875286918386738573827381736352763287a18490984063a85286a6858673857382738173a653635287a185a184a14081637176218490327061a5a685857352739173817321738073a6537653635287a185a184a1a371537170313270))).map Grid.toRows)
private def box27686_18_gram854_run0 : Option (Grid 12) := box27686_18_gram854_run0Rows.map Grid.ofRows
private theorem box27686_18_gram854_run0_eq : (box27686_18_gram852_right.bind (run row27686Orientation.signs 32 0x98b686739653635276329541984096b863875286918386738573827381736352763287a18490984063a85286a6858673857382738173a653635287a185a184a14081637176218490327061a5a685857352739173817321738073a6537653635287a185a184a1a371537170313270)) = box27686_18_gram854_run0 := by decide +kernel

private def box27686_18_gram854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram854_run0.bind (run row27686Orientation.signs 23 0x98b686739653635276329541984096b863875286918386738573827381736352763287a18490984063a85286a685))).map Grid.toRows)
private def box27686_18_gram854_run32 : Option (Grid 12) := box27686_18_gram854_run32Rows.map Grid.ofRows
private theorem box27686_18_gram854_run32_eq : (box27686_18_gram854_run0.bind (run row27686Orientation.signs 23 0x98b686739653635276329541984096b863875286918386738573827381736352763287a18490984063a85286a685)) = box27686_18_gram854_run32 := by decide +kernel

private theorem box27686_18_gram854_run : box27686_18_gram852_right.bind (run row27686Orientation.signs 55 0x98b686739653635276329541984096b863875286918386738573827381736352763287a18490984063a85286a6858673857382738173a653635287a185a184a14081637176218490327061a5a685857352739173817321738073a6537653635287a185a184a1a371537170313270) = box27686_18_gram854_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x98b686739653635276329541984096b863875286918386738573827381736352763287a18490984063a85286a6858673857382738173a653635287a185a184a14081637176218490327061a5a685857352739173817321738073a6537653635287a185a184a1a371537170313270 box27686_18_gram854_run0_eq (box27686_18_gram854_run32_eq)

def box27686_18_gram854 : Tree 12 := .close 55 0x98b686739653635276329541984096b863875286918386738573827381736352763287a18490984063a85286a6858673857382738173a653635287a185a184a14081637176218490327061a5a685857352739173817321738073a6537653635287a185a184a1a371537170313270
private theorem box27686_18_gram854_checked : box27686_18_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram852_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram854_run (by decide +kernel)

def box27686_18_gram852 : Tree 12 := .split 14 0x9783857352738173637287a15471537184a78173765387a175a1a471 3 7 (82254508546925) box27686_18_gram853 box27686_18_gram854
private theorem box27686_18_gram852_checked : box27686_18_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram850_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram852_run box27686_18_gram852_left_eq box27686_18_gram852_right_eq box27686_18_gram853_checked box27686_18_gram854_checked

def box27686_18_gram850 : Tree 12 := .split 9 0x8173607243903270765375a1537140717031 1 10 (57813678873000) box27686_18_gram851 box27686_18_gram852
private theorem box27686_18_gram850_checked : box27686_18_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram848_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram850_run box27686_18_gram850_left_eq box27686_18_gram850_right_eq box27686_18_gram851_checked box27686_18_gram852_checked

def box27686_18_gram848 : Tree 12 := .split 8 0x63729783765363723270983080737031 1 7 (-34816164198943) box27686_18_gram849 box27686_18_gram850
private theorem box27686_18_gram848_checked : box27686_18_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram842_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram848_run box27686_18_gram848_left_eq box27686_18_gram848_right_eq box27686_18_gram849_checked box27686_18_gram850_checked

def box27686_18_gram842 : Tree 12 := .split 2 0x87a175a1 3 7 (76300079227523) box27686_18_gram843 box27686_18_gram848
private theorem box27686_18_gram842_checked : box27686_18_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram832_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram842_run box27686_18_gram842_left_eq box27686_18_gram842_right_eq box27686_18_gram843_checked box27686_18_gram848_checked

def box27686_18_gram832 : Tree 12 := .split 0 0x0 1 10 (46314921535971) box27686_18_gram833 box27686_18_gram842
private theorem box27686_18_gram832_checked : box27686_18_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram830_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram832_run box27686_18_gram832_left_eq box27686_18_gram832_right_eq box27686_18_gram833_checked box27686_18_gram842_checked

def box27686_18_gram830 : Tree 12 := .split 0 0x0 1 7 (-46314921535972) box27686_18_gram831 box27686_18_gram832
theorem box27686_18_gram830_checked : box27686_18_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram829_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram830_run box27686_18_gram830_left_eq box27686_18_gram830_right_eq box27686_18_gram831_checked box27686_18_gram832_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
