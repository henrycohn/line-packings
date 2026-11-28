module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

/-! # Gram checks for row 36653 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_4_gram146_run : box36653_4_gram120_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram120_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram120_right

private def box36653_4_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram120_right 0 0 0 8 (42575925275774) false).map Grid.toRows)
private def box36653_4_gram146_left : Option (Grid 11) := box36653_4_gram146_leftRows.map Grid.ofRows
private theorem box36653_4_gram146_left_eq : splitChild? row36653Orientation.signs box36653_4_gram120_right 0 0 0 8 (42575925275774) false = box36653_4_gram146_left := by decide +kernel

private def box36653_4_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram120_right 0 0 0 8 (42575925275774) true).map Grid.toRows)
private def box36653_4_gram146_right : Option (Grid 11) := box36653_4_gram146_rightRows.map Grid.ofRows
private theorem box36653_4_gram146_right_eq : splitChild? row36653Orientation.signs box36653_4_gram120_right 0 0 0 8 (42575925275774) true = box36653_4_gram146_right := by decide +kernel

private def box36653_4_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram146_left.bind (run row36653Orientation.signs 3 0xa08360833180))).map Grid.toRows)
private def box36653_4_gram147_run0 : Option (Grid 11) := box36653_4_gram147_run0Rows.map Grid.ofRows
private theorem box36653_4_gram147_run0_eq : (box36653_4_gram146_left.bind (run row36653Orientation.signs 3 0xa08360833180)) = box36653_4_gram147_run0 := by decide +kernel

private theorem box36653_4_gram147_run : box36653_4_gram146_left.bind (run row36653Orientation.signs 3 0xa08360833180) = box36653_4_gram147_run0 :=
  box36653_4_gram147_run0_eq

private def box36653_4_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram147_run0 0 0 5 8 (-145103347932144) false).map Grid.toRows)
private def box36653_4_gram147_left : Option (Grid 11) := box36653_4_gram147_leftRows.map Grid.ofRows
private theorem box36653_4_gram147_left_eq : splitChild? row36653Orientation.signs box36653_4_gram147_run0 0 0 5 8 (-145103347932144) false = box36653_4_gram147_left := by decide +kernel

private def box36653_4_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram147_run0 0 0 5 8 (-145103347932144) true).map Grid.toRows)
private def box36653_4_gram147_right : Option (Grid 11) := box36653_4_gram147_rightRows.map Grid.ofRows
private theorem box36653_4_gram147_right_eq : splitChild? row36653Orientation.signs box36653_4_gram147_run0 0 0 5 8 (-145103347932144) true = box36653_4_gram147_right := by decide +kernel

private def box36653_4_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram147_left.bind (run row36653Orientation.signs 8 0x4083806340634361648063803160613080636052652061846052405165a854a881a5))).map Grid.toRows)
private def box36653_4_gram148_run0 : Option (Grid 11) := box36653_4_gram148_run0Rows.map Grid.ofRows
private theorem box36653_4_gram148_run0_eq : (box36653_4_gram147_left.bind (run row36653Orientation.signs 8 0x4083806340634361648063803160613080636052652061846052405165a854a881a5)) = box36653_4_gram148_run0 := by decide +kernel

private def box36653_4_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram148_run0.bind (run row36653Orientation.signs 8 0x408380634063436164806380316061308063))).map Grid.toRows)
private def box36653_4_gram148_run8 : Option (Grid 11) := box36653_4_gram148_run8Rows.map Grid.ofRows
private theorem box36653_4_gram148_run8_eq : (box36653_4_gram148_run0.bind (run row36653Orientation.signs 8 0x408380634063436164806380316061308063)) = box36653_4_gram148_run8 := by decide +kernel

private def box36653_4_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram148_run8.bind (run row36653Orientation.signs 1 0x4083))).map Grid.toRows)
private def box36653_4_gram148_run16 : Option (Grid 11) := box36653_4_gram148_run16Rows.map Grid.ofRows
private theorem box36653_4_gram148_run16_eq : (box36653_4_gram148_run8.bind (run row36653Orientation.signs 1 0x4083)) = box36653_4_gram148_run16 := by decide +kernel

private theorem box36653_4_gram148_run : box36653_4_gram147_left.bind (run row36653Orientation.signs 17 0x4083806340634361648063803160613080636052652061846052405165a854a881a5) = box36653_4_gram148_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x4083806340634361648063803160613080636052652061846052405165a854a881a5 box36653_4_gram148_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x408380634063436164806380316061308063 box36653_4_gram148_run8_eq (box36653_4_gram148_run16_eq))

def box36653_4_gram148 : Tree 11 := .close 17 0x4083806340634361648063803160613080636052652061846052405165a854a881a5
private theorem box36653_4_gram148_checked : box36653_4_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram147_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram148_run (by decide +kernel)

private theorem box36653_4_gram149_run : box36653_4_gram147_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram147_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram147_right

private def box36653_4_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram147_right 0 0 0 5 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram149_left : Option (Grid 11) := box36653_4_gram149_leftRows.map Grid.ofRows
private theorem box36653_4_gram149_left_eq : splitChild? row36653Orientation.signs box36653_4_gram147_right 0 0 0 5 (170735203596235) false = box36653_4_gram149_left := by decide +kernel

private def box36653_4_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram147_right 0 0 0 5 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram149_right : Option (Grid 11) := box36653_4_gram149_rightRows.map Grid.ofRows
private theorem box36653_4_gram149_right_eq : splitChild? row36653Orientation.signs box36653_4_gram147_right 0 0 0 5 (170735203596235) true = box36653_4_gram149_right := by decide +kernel

private def box36653_4_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram149_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_4_gram150_run0 : Option (Grid 11) := box36653_4_gram150_run0Rows.map Grid.ofRows
private theorem box36653_4_gram150_run0_eq : (box36653_4_gram149_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_4_gram150_run0 := by decide +kernel

private theorem box36653_4_gram150_run : box36653_4_gram149_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_4_gram150_run0 :=
  box36653_4_gram150_run0_eq

private def box36653_4_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram150_run0 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram150_left : Option (Grid 11) := box36653_4_gram150_leftRows.map Grid.ofRows
private theorem box36653_4_gram150_left_eq : splitChild? row36653Orientation.signs box36653_4_gram150_run0 0 0 5 8 (-119471492268052) false = box36653_4_gram150_left := by decide +kernel

private def box36653_4_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram150_run0 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram150_right : Option (Grid 11) := box36653_4_gram150_rightRows.map Grid.ofRows
private theorem box36653_4_gram150_right_eq : splitChild? row36653Orientation.signs box36653_4_gram150_run0 0 0 5 8 (-119471492268052) true = box36653_4_gram150_right := by decide +kernel

private def box36653_4_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram150_left.bind (run row36653Orientation.signs 8 0x54205410421042a64286408664a5a685605240516580541040a6a6856582a05260528250821065a8a2858150))).map Grid.toRows)
private def box36653_4_gram151_run0 : Option (Grid 11) := box36653_4_gram151_run0Rows.map Grid.ofRows
private theorem box36653_4_gram151_run0_eq : (box36653_4_gram150_left.bind (run row36653Orientation.signs 8 0x54205410421042a64286408664a5a685605240516580541040a6a6856582a05260528250821065a8a2858150)) = box36653_4_gram151_run0 := by decide +kernel

private def box36653_4_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram151_run0.bind (run row36653Orientation.signs 8 0x54205410421042a64286408664a5a685605240516580541040a6a685))).map Grid.toRows)
private def box36653_4_gram151_run8 : Option (Grid 11) := box36653_4_gram151_run8Rows.map Grid.ofRows
private theorem box36653_4_gram151_run8_eq : (box36653_4_gram151_run0.bind (run row36653Orientation.signs 8 0x54205410421042a64286408664a5a685605240516580541040a6a685)) = box36653_4_gram151_run8 := by decide +kernel

private def box36653_4_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram151_run8.bind (run row36653Orientation.signs 6 0x54205410421042a642864086))).map Grid.toRows)
private def box36653_4_gram151_run16 : Option (Grid 11) := box36653_4_gram151_run16Rows.map Grid.ofRows
private theorem box36653_4_gram151_run16_eq : (box36653_4_gram151_run8.bind (run row36653Orientation.signs 6 0x54205410421042a642864086)) = box36653_4_gram151_run16 := by decide +kernel

private theorem box36653_4_gram151_run : box36653_4_gram150_left.bind (run row36653Orientation.signs 22 0x54205410421042a64286408664a5a685605240516580541040a6a6856582a05260528250821065a8a2858150) = box36653_4_gram151_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x54205410421042a64286408664a5a685605240516580541040a6a6856582a05260528250821065a8a2858150 box36653_4_gram151_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x54205410421042a64286408664a5a685605240516580541040a6a685 box36653_4_gram151_run8_eq (box36653_4_gram151_run16_eq))

def box36653_4_gram151 : Tree 11 := .close 22 0x54205410421042a64286408664a5a685605240516580541040a6a6856582a05260528250821065a8a2858150
private theorem box36653_4_gram151_checked : box36653_4_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram150_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram151_run (by decide +kernel)

private def box36653_4_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram150_right.bind (run row36653Orientation.signs 8 0x54215410421054a642a621a640a6a685a165a0656184645360526532613254a1a1803250612053a84286a085a365a0525310321064a8a685a2856582318082508150))).map Grid.toRows)
private def box36653_4_gram152_run0 : Option (Grid 11) := box36653_4_gram152_run0Rows.map Grid.ofRows
private theorem box36653_4_gram152_run0_eq : (box36653_4_gram150_right.bind (run row36653Orientation.signs 8 0x54215410421054a642a621a640a6a685a165a0656184645360526532613254a1a1803250612053a84286a085a365a0525310321064a8a685a2856582318082508150)) = box36653_4_gram152_run0 := by decide +kernel

private def box36653_4_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram152_run0.bind (run row36653Orientation.signs 8 0x54215410421054a642a621a640a6a685a165a0656184645360526532613254a1a1803250612053a84286a085a365a0525310))).map Grid.toRows)
private def box36653_4_gram152_run8 : Option (Grid 11) := box36653_4_gram152_run8Rows.map Grid.ofRows
private theorem box36653_4_gram152_run8_eq : (box36653_4_gram152_run0.bind (run row36653Orientation.signs 8 0x54215410421054a642a621a640a6a685a165a0656184645360526532613254a1a1803250612053a84286a085a365a0525310)) = box36653_4_gram152_run8 := by decide +kernel

private def box36653_4_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram152_run8.bind (run row36653Orientation.signs 8 0x54215410421054a642a621a640a6a685a165a0656184645360526532613254a1a180))).map Grid.toRows)
private def box36653_4_gram152_run16 : Option (Grid 11) := box36653_4_gram152_run16Rows.map Grid.ofRows
private theorem box36653_4_gram152_run16_eq : (box36653_4_gram152_run8.bind (run row36653Orientation.signs 8 0x54215410421054a642a621a640a6a685a165a0656184645360526532613254a1a180)) = box36653_4_gram152_run16 := by decide +kernel

private def box36653_4_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram152_run16.bind (run row36653Orientation.signs 8 0x54215410421054a642a621a640a6a685a165))).map Grid.toRows)
private def box36653_4_gram152_run24 : Option (Grid 11) := box36653_4_gram152_run24Rows.map Grid.ofRows
private theorem box36653_4_gram152_run24_eq : (box36653_4_gram152_run16.bind (run row36653Orientation.signs 8 0x54215410421054a642a621a640a6a685a165)) = box36653_4_gram152_run24 := by decide +kernel

private def box36653_4_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram152_run24.bind (run row36653Orientation.signs 1 0x5421))).map Grid.toRows)
private def box36653_4_gram152_run32 : Option (Grid 11) := box36653_4_gram152_run32Rows.map Grid.ofRows
private theorem box36653_4_gram152_run32_eq : (box36653_4_gram152_run24.bind (run row36653Orientation.signs 1 0x5421)) = box36653_4_gram152_run32 := by decide +kernel

private theorem box36653_4_gram152_run : box36653_4_gram150_right.bind (run row36653Orientation.signs 33 0x54215410421054a642a621a640a6a685a165a0656184645360526532613254a1a1803250612053a84286a085a365a0525310321064a8a685a2856582318082508150) = box36653_4_gram152_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x54215410421054a642a621a640a6a685a165a0656184645360526532613254a1a1803250612053a84286a085a365a0525310321064a8a685a2856582318082508150 box36653_4_gram152_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x54215410421054a642a621a640a6a685a165a0656184645360526532613254a1a1803250612053a84286a085a365a0525310 box36653_4_gram152_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x54215410421054a642a621a640a6a685a165a0656184645360526532613254a1a180 box36653_4_gram152_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x54215410421054a642a621a640a6a685a165 box36653_4_gram152_run24_eq (box36653_4_gram152_run32_eq))))

def box36653_4_gram152 : Tree 11 := .close 33 0x54215410421054a642a621a640a6a685a165a0656184645360526532613254a1a1803250612053a84286a085a365a0525310321064a8a685a2856582318082508150
private theorem box36653_4_gram152_checked : box36653_4_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram150_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram152_run (by decide +kernel)

def box36653_4_gram150 : Tree 11 := .split 2 0x40512150 5 8 (-119471492268052) box36653_4_gram151 box36653_4_gram152
private theorem box36653_4_gram150_checked : box36653_4_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram149_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram150_run box36653_4_gram150_left_eq box36653_4_gram150_right_eq box36653_4_gram151_checked box36653_4_gram152_checked

private def box36653_4_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram149_right.bind (run row36653Orientation.signs 2 0x21506520))).map Grid.toRows)
private def box36653_4_gram153_run0 : Option (Grid 11) := box36653_4_gram153_run0Rows.map Grid.ofRows
private theorem box36653_4_gram153_run0_eq : (box36653_4_gram149_right.bind (run row36653Orientation.signs 2 0x21506520)) = box36653_4_gram153_run0 := by decide +kernel

private theorem box36653_4_gram153_run : box36653_4_gram149_right.bind (run row36653Orientation.signs 2 0x21506520) = box36653_4_gram153_run0 :=
  box36653_4_gram153_run0_eq

private def box36653_4_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram153_run0 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram153_left : Option (Grid 11) := box36653_4_gram153_leftRows.map Grid.ofRows
private theorem box36653_4_gram153_left_eq : splitChild? row36653Orientation.signs box36653_4_gram153_run0 0 0 5 8 (-119471492268052) false = box36653_4_gram153_left := by decide +kernel

private def box36653_4_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram153_run0 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram153_right : Option (Grid 11) := box36653_4_gram153_rightRows.map Grid.ofRows
private theorem box36653_4_gram153_right_eq : splitChild? row36653Orientation.signs box36653_4_gram153_run0 0 0 5 8 (-119471492268052) true = box36653_4_gram153_right := by decide +kernel

private def box36653_4_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram153_left.bind (run row36653Orientation.signs 8 0x8054405150415410408660846052405164a065806520541040a6a685a06260526520a6856052405165a854a8a285))).map Grid.toRows)
private def box36653_4_gram154_run0 : Option (Grid 11) := box36653_4_gram154_run0Rows.map Grid.ofRows
private theorem box36653_4_gram154_run0_eq : (box36653_4_gram153_left.bind (run row36653Orientation.signs 8 0x8054405150415410408660846052405164a065806520541040a6a685a06260526520a6856052405165a854a8a285)) = box36653_4_gram154_run0 := by decide +kernel

private def box36653_4_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram154_run0.bind (run row36653Orientation.signs 8 0x8054405150415410408660846052405164a065806520541040a6a685a062))).map Grid.toRows)
private def box36653_4_gram154_run8 : Option (Grid 11) := box36653_4_gram154_run8Rows.map Grid.ofRows
private theorem box36653_4_gram154_run8_eq : (box36653_4_gram154_run0.bind (run row36653Orientation.signs 8 0x8054405150415410408660846052405164a065806520541040a6a685a062)) = box36653_4_gram154_run8 := by decide +kernel

private def box36653_4_gram154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram154_run8.bind (run row36653Orientation.signs 7 0x8054405150415410408660846052))).map Grid.toRows)
private def box36653_4_gram154_run16 : Option (Grid 11) := box36653_4_gram154_run16Rows.map Grid.ofRows
private theorem box36653_4_gram154_run16_eq : (box36653_4_gram154_run8.bind (run row36653Orientation.signs 7 0x8054405150415410408660846052)) = box36653_4_gram154_run16 := by decide +kernel

private theorem box36653_4_gram154_run : box36653_4_gram153_left.bind (run row36653Orientation.signs 23 0x8054405150415410408660846052405164a065806520541040a6a685a06260526520a6856052405165a854a8a285) = box36653_4_gram154_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x8054405150415410408660846052405164a065806520541040a6a685a06260526520a6856052405165a854a8a285 box36653_4_gram154_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x8054405150415410408660846052405164a065806520541040a6a685a062 box36653_4_gram154_run8_eq (box36653_4_gram154_run16_eq))

def box36653_4_gram154 : Tree 11 := .close 23 0x8054405150415410408660846052405164a065806520541040a6a685a06260526520a6856052405165a854a8a285
private theorem box36653_4_gram154_checked : box36653_4_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram153_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram154_run (by decide +kernel)

private def box36653_4_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram153_right.bind (run row36653Orientation.signs 8 0x4051a365a680a085a05260525310a685a2856582318082508150))).map Grid.toRows)
private def box36653_4_gram155_run0 : Option (Grid 11) := box36653_4_gram155_run0Rows.map Grid.ofRows
private theorem box36653_4_gram155_run0_eq : (box36653_4_gram153_right.bind (run row36653Orientation.signs 8 0x4051a365a680a085a05260525310a685a2856582318082508150)) = box36653_4_gram155_run0 := by decide +kernel

private def box36653_4_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram155_run0.bind (run row36653Orientation.signs 5 0x4051a365a680a085a052))).map Grid.toRows)
private def box36653_4_gram155_run8 : Option (Grid 11) := box36653_4_gram155_run8Rows.map Grid.ofRows
private theorem box36653_4_gram155_run8_eq : (box36653_4_gram155_run0.bind (run row36653Orientation.signs 5 0x4051a365a680a085a052)) = box36653_4_gram155_run8 := by decide +kernel

private theorem box36653_4_gram155_run : box36653_4_gram153_right.bind (run row36653Orientation.signs 13 0x4051a365a680a085a05260525310a685a2856582318082508150) = box36653_4_gram155_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4051a365a680a085a05260525310a685a2856582318082508150 box36653_4_gram155_run0_eq (box36653_4_gram155_run8_eq)

private def box36653_4_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram155_run8 0 0 0 8 (16944069611682) false).map Grid.toRows)
private def box36653_4_gram155_left : Option (Grid 11) := box36653_4_gram155_leftRows.map Grid.ofRows
private theorem box36653_4_gram155_left_eq : splitChild? row36653Orientation.signs box36653_4_gram155_run8 0 0 0 8 (16944069611682) false = box36653_4_gram155_left := by decide +kernel

private def box36653_4_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram155_run8 0 0 0 8 (16944069611682) true).map Grid.toRows)
private def box36653_4_gram155_right : Option (Grid 11) := box36653_4_gram155_rightRows.map Grid.ofRows
private theorem box36653_4_gram155_right_eq : splitChild? row36653Orientation.signs box36653_4_gram155_run8 0 0 0 8 (16944069611682) true = box36653_4_gram155_right := by decide +kernel

private def box36653_4_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram155_left.bind (run row36653Orientation.signs 8 0x421021a642864086a165618460846052405164a065206120541054a640a660836582605265324081a68053803280a180825081508130))).map Grid.toRows)
private def box36653_4_gram156_run0 : Option (Grid 11) := box36653_4_gram156_run0Rows.map Grid.ofRows
private theorem box36653_4_gram156_run0_eq : (box36653_4_gram155_left.bind (run row36653Orientation.signs 8 0x421021a642864086a165618460846052405164a065206120541054a640a660836582605265324081a68053803280a180825081508130)) = box36653_4_gram156_run0 := by decide +kernel

private def box36653_4_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram156_run0.bind (run row36653Orientation.signs 8 0x421021a642864086a165618460846052405164a065206120541054a640a66083658260526532))).map Grid.toRows)
private def box36653_4_gram156_run8 : Option (Grid 11) := box36653_4_gram156_run8Rows.map Grid.ofRows
private theorem box36653_4_gram156_run8_eq : (box36653_4_gram156_run0.bind (run row36653Orientation.signs 8 0x421021a642864086a165618460846052405164a065206120541054a640a66083658260526532)) = box36653_4_gram156_run8 := by decide +kernel

private def box36653_4_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram156_run8.bind (run row36653Orientation.signs 8 0x421021a642864086a165618460846052405164a06520))).map Grid.toRows)
private def box36653_4_gram156_run16 : Option (Grid 11) := box36653_4_gram156_run16Rows.map Grid.ofRows
private theorem box36653_4_gram156_run16_eq : (box36653_4_gram156_run8.bind (run row36653Orientation.signs 8 0x421021a642864086a165618460846052405164a06520)) = box36653_4_gram156_run16 := by decide +kernel

private def box36653_4_gram156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram156_run16.bind (run row36653Orientation.signs 3 0x421021a64286))).map Grid.toRows)
private def box36653_4_gram156_run24 : Option (Grid 11) := box36653_4_gram156_run24Rows.map Grid.ofRows
private theorem box36653_4_gram156_run24_eq : (box36653_4_gram156_run16.bind (run row36653Orientation.signs 3 0x421021a64286)) = box36653_4_gram156_run24 := by decide +kernel

private theorem box36653_4_gram156_run : box36653_4_gram155_left.bind (run row36653Orientation.signs 27 0x421021a642864086a165618460846052405164a065206120541054a640a660836582605265324081a68053803280a180825081508130) = box36653_4_gram156_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x421021a642864086a165618460846052405164a065206120541054a640a660836582605265324081a68053803280a180825081508130 box36653_4_gram156_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x421021a642864086a165618460846052405164a065206120541054a640a66083658260526532 box36653_4_gram156_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x421021a642864086a165618460846052405164a06520 box36653_4_gram156_run16_eq (box36653_4_gram156_run24_eq)))

def box36653_4_gram156 : Tree 11 := .close 27 0x421021a642864086a165618460846052405164a065206120541054a640a660836582605265324081a68053803280a180825081508130
private theorem box36653_4_gram156_checked : box36653_4_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram155_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram156_run (by decide +kernel)

private def box36653_4_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram155_right.bind (run row36653Orientation.signs 8 0x61a561848162a142a68064806520421042862186408681a561a560a46184a08360a2a142405164a042a0a68065205410421040a64286a36560a4a0836052405164a0a680a3605310a285a085a083658254a1a680a180318082508150))).map Grid.toRows)
private def box36653_4_gram157_run0 : Option (Grid 11) := box36653_4_gram157_run0Rows.map Grid.ofRows
private theorem box36653_4_gram157_run0_eq : (box36653_4_gram155_right.bind (run row36653Orientation.signs 8 0x61a561848162a142a68064806520421042862186408681a561a560a46184a08360a2a142405164a042a0a68065205410421040a64286a36560a4a0836052405164a0a680a3605310a285a085a083658254a1a680a180318082508150)) = box36653_4_gram157_run0 := by decide +kernel

private def box36653_4_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram157_run0.bind (run row36653Orientation.signs 8 0x61a561848162a142a68064806520421042862186408681a561a560a46184a08360a2a142405164a042a0a68065205410421040a64286a36560a4a0836052405164a0a680a3605310a285a085))).map Grid.toRows)
private def box36653_4_gram157_run8 : Option (Grid 11) := box36653_4_gram157_run8Rows.map Grid.ofRows
private theorem box36653_4_gram157_run8_eq : (box36653_4_gram157_run0.bind (run row36653Orientation.signs 8 0x61a561848162a142a68064806520421042862186408681a561a560a46184a08360a2a142405164a042a0a68065205410421040a64286a36560a4a0836052405164a0a680a3605310a285a085)) = box36653_4_gram157_run8 := by decide +kernel

private def box36653_4_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram157_run8.bind (run row36653Orientation.signs 8 0x61a561848162a142a68064806520421042862186408681a561a560a46184a08360a2a142405164a042a0a68065205410421040a64286a36560a4a083))).map Grid.toRows)
private def box36653_4_gram157_run16 : Option (Grid 11) := box36653_4_gram157_run16Rows.map Grid.ofRows
private theorem box36653_4_gram157_run16_eq : (box36653_4_gram157_run8.bind (run row36653Orientation.signs 8 0x61a561848162a142a68064806520421042862186408681a561a560a46184a08360a2a142405164a042a0a68065205410421040a64286a36560a4a083)) = box36653_4_gram157_run16 := by decide +kernel

private def box36653_4_gram157_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram157_run16.bind (run row36653Orientation.signs 8 0x61a561848162a142a68064806520421042862186408681a561a560a46184a08360a2a142405164a042a0a680))).map Grid.toRows)
private def box36653_4_gram157_run24 : Option (Grid 11) := box36653_4_gram157_run24Rows.map Grid.ofRows
private theorem box36653_4_gram157_run24_eq : (box36653_4_gram157_run16.bind (run row36653Orientation.signs 8 0x61a561848162a142a68064806520421042862186408681a561a560a46184a08360a2a142405164a042a0a680)) = box36653_4_gram157_run24 := by decide +kernel

private def box36653_4_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram157_run24.bind (run row36653Orientation.signs 8 0x61a561848162a142a68064806520421042862186408681a561a560a4))).map Grid.toRows)
private def box36653_4_gram157_run32 : Option (Grid 11) := box36653_4_gram157_run32Rows.map Grid.ofRows
private theorem box36653_4_gram157_run32_eq : (box36653_4_gram157_run24.bind (run row36653Orientation.signs 8 0x61a561848162a142a68064806520421042862186408681a561a560a4)) = box36653_4_gram157_run32 := by decide +kernel

private def box36653_4_gram157_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram157_run32.bind (run row36653Orientation.signs 6 0x61a561848162a142a6806480))).map Grid.toRows)
private def box36653_4_gram157_run40 : Option (Grid 11) := box36653_4_gram157_run40Rows.map Grid.ofRows
private theorem box36653_4_gram157_run40_eq : (box36653_4_gram157_run32.bind (run row36653Orientation.signs 6 0x61a561848162a142a6806480)) = box36653_4_gram157_run40 := by decide +kernel

private theorem box36653_4_gram157_run : box36653_4_gram155_right.bind (run row36653Orientation.signs 46 0x61a561848162a142a68064806520421042862186408681a561a560a46184a08360a2a142405164a042a0a68065205410421040a64286a36560a4a0836052405164a0a680a3605310a285a085a083658254a1a680a180318082508150) = box36653_4_gram157_run40 :=
  run_from_eq row36653Orientation.signs 8 38 0x61a561848162a142a68064806520421042862186408681a561a560a46184a08360a2a142405164a042a0a68065205410421040a64286a36560a4a0836052405164a0a680a3605310a285a085a083658254a1a680a180318082508150 box36653_4_gram157_run0_eq (run_from_eq row36653Orientation.signs 8 30 0x61a561848162a142a68064806520421042862186408681a561a560a46184a08360a2a142405164a042a0a68065205410421040a64286a36560a4a0836052405164a0a680a3605310a285a085 box36653_4_gram157_run8_eq (run_from_eq row36653Orientation.signs 8 22 0x61a561848162a142a68064806520421042862186408681a561a560a46184a08360a2a142405164a042a0a68065205410421040a64286a36560a4a083 box36653_4_gram157_run16_eq (run_from_eq row36653Orientation.signs 8 14 0x61a561848162a142a68064806520421042862186408681a561a560a46184a08360a2a142405164a042a0a680 box36653_4_gram157_run24_eq (run_from_eq row36653Orientation.signs 8 6 0x61a561848162a142a68064806520421042862186408681a561a560a4 box36653_4_gram157_run32_eq (box36653_4_gram157_run40_eq)))))

def box36653_4_gram157 : Tree 11 := .close 46 0x61a561848162a142a68064806520421042862186408681a561a560a46184a08360a2a142405164a042a0a68065205410421040a64286a36560a4a0836052405164a0a680a3605310a285a085a083658254a1a680a180318082508150
private theorem box36653_4_gram157_checked : box36653_4_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram155_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram157_run (by decide +kernel)

def box36653_4_gram155 : Tree 11 := .split 13 0x4051a365a680a085a05260525310a685a2856582318082508150 0 8 (16944069611682) box36653_4_gram156 box36653_4_gram157
private theorem box36653_4_gram155_checked : box36653_4_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram153_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram155_run box36653_4_gram155_left_eq box36653_4_gram155_right_eq box36653_4_gram156_checked box36653_4_gram157_checked

def box36653_4_gram153 : Tree 11 := .split 2 0x21506520 5 8 (-119471492268052) box36653_4_gram154 box36653_4_gram155
private theorem box36653_4_gram153_checked : box36653_4_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram149_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram153_run box36653_4_gram153_left_eq box36653_4_gram153_right_eq box36653_4_gram154_checked box36653_4_gram155_checked

def box36653_4_gram149 : Tree 11 := .split 0 0x0 0 5 (170735203596235) box36653_4_gram150 box36653_4_gram153
private theorem box36653_4_gram149_checked : box36653_4_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram147_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram149_run box36653_4_gram149_left_eq box36653_4_gram149_right_eq box36653_4_gram150_checked box36653_4_gram153_checked

def box36653_4_gram147 : Tree 11 := .split 3 0xa08360833180 5 8 (-145103347932144) box36653_4_gram148 box36653_4_gram149
private theorem box36653_4_gram147_checked : box36653_4_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram146_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram147_run box36653_4_gram147_left_eq box36653_4_gram147_right_eq box36653_4_gram148_checked box36653_4_gram149_checked

private def box36653_4_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram146_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_4_gram158_run0 : Option (Grid 11) := box36653_4_gram158_run0Rows.map Grid.ofRows
private theorem box36653_4_gram158_run0_eq : (box36653_4_gram146_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_4_gram158_run0 := by decide +kernel

private theorem box36653_4_gram158_run : box36653_4_gram146_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_4_gram158_run0 :=
  box36653_4_gram158_run0_eq

private def box36653_4_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram158_run0 0 0 5 8 (-145103347932144) false).map Grid.toRows)
private def box36653_4_gram158_left : Option (Grid 11) := box36653_4_gram158_leftRows.map Grid.ofRows
private theorem box36653_4_gram158_left_eq : splitChild? row36653Orientation.signs box36653_4_gram158_run0 0 0 5 8 (-145103347932144) false = box36653_4_gram158_left := by decide +kernel

private def box36653_4_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram158_run0 0 0 5 8 (-145103347932144) true).map Grid.toRows)
private def box36653_4_gram158_right : Option (Grid 11) := box36653_4_gram158_rightRows.map Grid.ofRows
private theorem box36653_4_gram158_right_eq : splitChild? row36653Orientation.signs box36653_4_gram158_run0 0 0 5 8 (-145103347932144) true = box36653_4_gram158_right := by decide +kernel

private def box36653_4_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram158_left.bind (run row36653Orientation.signs 8 0x6052652060526520605243806520a2856052405165a854a882a5))).map Grid.toRows)
private def box36653_4_gram159_run0 : Option (Grid 11) := box36653_4_gram159_run0Rows.map Grid.ofRows
private theorem box36653_4_gram159_run0_eq : (box36653_4_gram158_left.bind (run row36653Orientation.signs 8 0x6052652060526520605243806520a2856052405165a854a882a5)) = box36653_4_gram159_run0 := by decide +kernel

private def box36653_4_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram159_run0.bind (run row36653Orientation.signs 5 0x60526520605265206052))).map Grid.toRows)
private def box36653_4_gram159_run8 : Option (Grid 11) := box36653_4_gram159_run8Rows.map Grid.ofRows
private theorem box36653_4_gram159_run8_eq : (box36653_4_gram159_run0.bind (run row36653Orientation.signs 5 0x60526520605265206052)) = box36653_4_gram159_run8 := by decide +kernel

private theorem box36653_4_gram159_run : box36653_4_gram158_left.bind (run row36653Orientation.signs 13 0x6052652060526520605243806520a2856052405165a854a882a5) = box36653_4_gram159_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x6052652060526520605243806520a2856052405165a854a882a5 box36653_4_gram159_run0_eq (box36653_4_gram159_run8_eq)

private def box36653_4_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram159_run8 0 0 0 5 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram159_left : Option (Grid 11) := box36653_4_gram159_leftRows.map Grid.ofRows
private theorem box36653_4_gram159_left_eq : splitChild? row36653Orientation.signs box36653_4_gram159_run8 0 0 0 5 (170735203596235) false = box36653_4_gram159_left := by decide +kernel

private def box36653_4_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram159_run8 0 0 0 5 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram159_right : Option (Grid 11) := box36653_4_gram159_rightRows.map Grid.ofRows
private theorem box36653_4_gram159_right_eq : splitChild? row36653Orientation.signs box36653_4_gram159_run8 0 0 0 5 (170735203596235) true = box36653_4_gram159_right := by decide +kernel

private def box36653_4_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram159_left.bind (run row36653Orientation.signs 8 0x504154606450654065205410408664a040a6a685a0526052))).map Grid.toRows)
private def box36653_4_gram160_run0 : Option (Grid 11) := box36653_4_gram160_run0Rows.map Grid.ofRows
private theorem box36653_4_gram160_run0_eq : (box36653_4_gram159_left.bind (run row36653Orientation.signs 8 0x504154606450654065205410408664a040a6a685a0526052)) = box36653_4_gram160_run0 := by decide +kernel

private def box36653_4_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram160_run0.bind (run row36653Orientation.signs 4 0x5041546064506540))).map Grid.toRows)
private def box36653_4_gram160_run8 : Option (Grid 11) := box36653_4_gram160_run8Rows.map Grid.ofRows
private theorem box36653_4_gram160_run8_eq : (box36653_4_gram160_run0.bind (run row36653Orientation.signs 4 0x5041546064506540)) = box36653_4_gram160_run8 := by decide +kernel

private theorem box36653_4_gram160_run : box36653_4_gram159_left.bind (run row36653Orientation.signs 12 0x504154606450654065205410408664a040a6a685a0526052) = box36653_4_gram160_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x504154606450654065205410408664a040a6a685a0526052 box36653_4_gram160_run0_eq (box36653_4_gram160_run8_eq)

def box36653_4_gram160 : Tree 11 := .close 12 0x504154606450654065205410408664a040a6a685a0526052
private theorem box36653_4_gram160_checked : box36653_4_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram159_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram160_run (by decide +kernel)

private def box36653_4_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram159_right.bind (run row36653Orientation.signs 8 0x40866480643043a6a68540856052405154806520))).map Grid.toRows)
private def box36653_4_gram161_run0 : Option (Grid 11) := box36653_4_gram161_run0Rows.map Grid.ofRows
private theorem box36653_4_gram161_run0_eq : (box36653_4_gram159_right.bind (run row36653Orientation.signs 8 0x40866480643043a6a68540856052405154806520)) = box36653_4_gram161_run0 := by decide +kernel

private def box36653_4_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram161_run0.bind (run row36653Orientation.signs 2 0x40866480))).map Grid.toRows)
private def box36653_4_gram161_run8 : Option (Grid 11) := box36653_4_gram161_run8Rows.map Grid.ofRows
private theorem box36653_4_gram161_run8_eq : (box36653_4_gram161_run0.bind (run row36653Orientation.signs 2 0x40866480)) = box36653_4_gram161_run8 := by decide +kernel

private theorem box36653_4_gram161_run : box36653_4_gram159_right.bind (run row36653Orientation.signs 10 0x40866480643043a6a68540856052405154806520) = box36653_4_gram161_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x40866480643043a6a68540856052405154806520 box36653_4_gram161_run0_eq (box36653_4_gram161_run8_eq)

def box36653_4_gram161 : Tree 11 := .close 10 0x40866480643043a6a68540856052405154806520
private theorem box36653_4_gram161_checked : box36653_4_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram159_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram161_run (by decide +kernel)

def box36653_4_gram159 : Tree 11 := .split 13 0x6052652060526520605243806520a2856052405165a854a882a5 0 5 (170735203596235) box36653_4_gram160 box36653_4_gram161
private theorem box36653_4_gram159_checked : box36653_4_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram158_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram159_run box36653_4_gram159_left_eq box36653_4_gram159_right_eq box36653_4_gram160_checked box36653_4_gram161_checked

private theorem box36653_4_gram162_run : box36653_4_gram158_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram158_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram158_right

private def box36653_4_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram158_right 0 0 0 5 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram162_left : Option (Grid 11) := box36653_4_gram162_leftRows.map Grid.ofRows
private theorem box36653_4_gram162_left_eq : splitChild? row36653Orientation.signs box36653_4_gram158_right 0 0 0 5 (170735203596235) false = box36653_4_gram162_left := by decide +kernel

private def box36653_4_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram158_right 0 0 0 5 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram162_right : Option (Grid 11) := box36653_4_gram162_rightRows.map Grid.ofRows
private theorem box36653_4_gram162_right_eq : splitChild? row36653Orientation.signs box36653_4_gram158_right 0 0 0 5 (170735203596235) true = box36653_4_gram162_right := by decide +kernel

private def box36653_4_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram162_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_4_gram163_run0 : Option (Grid 11) := box36653_4_gram163_run0Rows.map Grid.ofRows
private theorem box36653_4_gram163_run0_eq : (box36653_4_gram162_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_4_gram163_run0 := by decide +kernel

private theorem box36653_4_gram163_run : box36653_4_gram162_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_4_gram163_run0 :=
  box36653_4_gram163_run0_eq

private def box36653_4_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram163_run0 0 0 0 8 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram163_left : Option (Grid 11) := box36653_4_gram163_leftRows.map Grid.ofRows
private theorem box36653_4_gram163_left_eq : splitChild? row36653Orientation.signs box36653_4_gram163_run0 0 0 0 8 (68207780939866) false = box36653_4_gram163_left := by decide +kernel

private def box36653_4_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram163_run0 0 0 0 8 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram163_right : Option (Grid 11) := box36653_4_gram163_rightRows.map Grid.ofRows
private theorem box36653_4_gram163_right_eq : splitChild? row36653Orientation.signs box36653_4_gram163_run0 0 0 0 8 (68207780939866) true = box36653_4_gram163_right := by decide +kernel

private def box36653_4_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram163_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_4_gram164_run0 : Option (Grid 11) := box36653_4_gram164_run0Rows.map Grid.ofRows
private theorem box36653_4_gram164_run0_eq : (box36653_4_gram163_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_4_gram164_run0 := by decide +kernel

private theorem box36653_4_gram164_run : box36653_4_gram163_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_4_gram164_run0 :=
  box36653_4_gram164_run0_eq

private def box36653_4_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram164_run0 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram164_left : Option (Grid 11) := box36653_4_gram164_leftRows.map Grid.ofRows
private theorem box36653_4_gram164_left_eq : splitChild? row36653Orientation.signs box36653_4_gram164_run0 0 0 5 8 (-119471492268052) false = box36653_4_gram164_left := by decide +kernel

private def box36653_4_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram164_run0 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram164_right : Option (Grid 11) := box36653_4_gram164_rightRows.map Grid.ofRows
private theorem box36653_4_gram164_right_eq : splitChild? row36653Orientation.signs box36653_4_gram164_run0 0 0 5 8 (-119471492268052) true = box36653_4_gram164_right := by decide +kernel

private def box36653_4_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram164_left.bind (run row36653Orientation.signs 8 0x806460526531648061803180814053a84086618464a0a685a0836052a3606520612040a6a68560526520a0526052405165a854a8a28553808150))).map Grid.toRows)
private def box36653_4_gram165_run0 : Option (Grid 11) := box36653_4_gram165_run0Rows.map Grid.ofRows
private theorem box36653_4_gram165_run0_eq : (box36653_4_gram164_left.bind (run row36653Orientation.signs 8 0x806460526531648061803180814053a84086618464a0a685a0836052a3606520612040a6a68560526520a0526052405165a854a8a28553808150)) = box36653_4_gram165_run0 := by decide +kernel

private def box36653_4_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram165_run0.bind (run row36653Orientation.signs 8 0x806460526531648061803180814053a84086618464a0a685a0836052a3606520612040a6a68560526520))).map Grid.toRows)
private def box36653_4_gram165_run8 : Option (Grid 11) := box36653_4_gram165_run8Rows.map Grid.ofRows
private theorem box36653_4_gram165_run8_eq : (box36653_4_gram165_run0.bind (run row36653Orientation.signs 8 0x806460526531648061803180814053a84086618464a0a685a0836052a3606520612040a6a68560526520)) = box36653_4_gram165_run8 := by decide +kernel

private def box36653_4_gram165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram165_run8.bind (run row36653Orientation.signs 8 0x806460526531648061803180814053a84086618464a0a685a083))).map Grid.toRows)
private def box36653_4_gram165_run16 : Option (Grid 11) := box36653_4_gram165_run16Rows.map Grid.ofRows
private theorem box36653_4_gram165_run16_eq : (box36653_4_gram165_run8.bind (run row36653Orientation.signs 8 0x806460526531648061803180814053a84086618464a0a685a083)) = box36653_4_gram165_run16 := by decide +kernel

private def box36653_4_gram165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram165_run16.bind (run row36653Orientation.signs 5 0x80646052653164806180))).map Grid.toRows)
private def box36653_4_gram165_run24 : Option (Grid 11) := box36653_4_gram165_run24Rows.map Grid.ofRows
private theorem box36653_4_gram165_run24_eq : (box36653_4_gram165_run16.bind (run row36653Orientation.signs 5 0x80646052653164806180)) = box36653_4_gram165_run24 := by decide +kernel

private theorem box36653_4_gram165_run : box36653_4_gram164_left.bind (run row36653Orientation.signs 29 0x806460526531648061803180814053a84086618464a0a685a0836052a3606520612040a6a68560526520a0526052405165a854a8a28553808150) = box36653_4_gram165_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x806460526531648061803180814053a84086618464a0a685a0836052a3606520612040a6a68560526520a0526052405165a854a8a28553808150 box36653_4_gram165_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x806460526531648061803180814053a84086618464a0a685a0836052a3606520612040a6a68560526520 box36653_4_gram165_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x806460526531648061803180814053a84086618464a0a685a083 box36653_4_gram165_run16_eq (box36653_4_gram165_run24_eq)))

def box36653_4_gram165 : Tree 11 := .close 29 0x806460526531648061803180814053a84086618464a0a685a0836052a3606520612040a6a68560526520a0526052405165a854a8a28553808150
private theorem box36653_4_gram165_checked : box36653_4_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram164_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram165_run (by decide +kernel)

private def box36653_4_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram164_right.bind (run row36653Orientation.signs 8 0x80535380853053a8a3655380531053a8a386a6856582318082508150))).map Grid.toRows)
private def box36653_4_gram166_run0 : Option (Grid 11) := box36653_4_gram166_run0Rows.map Grid.ofRows
private theorem box36653_4_gram166_run0_eq : (box36653_4_gram164_right.bind (run row36653Orientation.signs 8 0x80535380853053a8a3655380531053a8a386a6856582318082508150)) = box36653_4_gram166_run0 := by decide +kernel

private def box36653_4_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram166_run0.bind (run row36653Orientation.signs 6 0x80535380853053a8a3655380))).map Grid.toRows)
private def box36653_4_gram166_run8 : Option (Grid 11) := box36653_4_gram166_run8Rows.map Grid.ofRows
private theorem box36653_4_gram166_run8_eq : (box36653_4_gram166_run0.bind (run row36653Orientation.signs 6 0x80535380853053a8a3655380)) = box36653_4_gram166_run8 := by decide +kernel

private theorem box36653_4_gram166_run : box36653_4_gram164_right.bind (run row36653Orientation.signs 14 0x80535380853053a8a3655380531053a8a386a6856582318082508150) = box36653_4_gram166_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x80535380853053a8a3655380531053a8a386a6856582318082508150 box36653_4_gram166_run0_eq (box36653_4_gram166_run8_eq)

def box36653_4_gram166 : Tree 11 := .close 14 0x80535380853053a8a3655380531053a8a386a6856582318082508150
private theorem box36653_4_gram166_checked : box36653_4_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram164_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram166_run (by decide +kernel)

def box36653_4_gram164 : Tree 11 := .split 1 0xa083 5 8 (-119471492268052) box36653_4_gram165 box36653_4_gram166
private theorem box36653_4_gram164_checked : box36653_4_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram163_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram164_run box36653_4_gram164_left_eq box36653_4_gram164_right_eq box36653_4_gram165_checked box36653_4_gram166_checked

private theorem box36653_4_gram167_run : box36653_4_gram163_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram163_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram163_right

private def box36653_4_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram163_right 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram167_left : Option (Grid 11) := box36653_4_gram167_leftRows.map Grid.ofRows
private theorem box36653_4_gram167_left_eq : splitChild? row36653Orientation.signs box36653_4_gram163_right 0 0 5 8 (-119471492268052) false = box36653_4_gram167_left := by decide +kernel

private def box36653_4_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram163_right 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram167_right : Option (Grid 11) := box36653_4_gram167_rightRows.map Grid.ofRows
private theorem box36653_4_gram167_right_eq : splitChild? row36653Orientation.signs box36653_4_gram163_right 0 0 5 8 (-119471492268052) true = box36653_4_gram167_right := by decide +kernel

private def box36653_4_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram167_left.bind (run row36653Orientation.signs 8 0x60846052405164806520541065a840864063a64364a0438040a6a083605265a8a364a643438040a6a685a083a3606520a685a38460524051548043806520a05260524051548065a8a2854051))).map Grid.toRows)
private def box36653_4_gram168_run0 : Option (Grid 11) := box36653_4_gram168_run0Rows.map Grid.ofRows
private theorem box36653_4_gram168_run0_eq : (box36653_4_gram167_left.bind (run row36653Orientation.signs 8 0x60846052405164806520541065a840864063a64364a0438040a6a083605265a8a364a643438040a6a685a083a3606520a685a38460524051548043806520a05260524051548065a8a2854051)) = box36653_4_gram168_run0 := by decide +kernel

private def box36653_4_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram168_run0.bind (run row36653Orientation.signs 8 0x60846052405164806520541065a840864063a64364a0438040a6a083605265a8a364a643438040a6a685a083a3606520a685a3846052405154804380))).map Grid.toRows)
private def box36653_4_gram168_run8 : Option (Grid 11) := box36653_4_gram168_run8Rows.map Grid.ofRows
private theorem box36653_4_gram168_run8_eq : (box36653_4_gram168_run0.bind (run row36653Orientation.signs 8 0x60846052405164806520541065a840864063a64364a0438040a6a083605265a8a364a643438040a6a685a083a3606520a685a3846052405154804380)) = box36653_4_gram168_run8 := by decide +kernel

private def box36653_4_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram168_run8.bind (run row36653Orientation.signs 8 0x60846052405164806520541065a840864063a64364a0438040a6a083605265a8a364a643438040a6a685a083))).map Grid.toRows)
private def box36653_4_gram168_run16 : Option (Grid 11) := box36653_4_gram168_run16Rows.map Grid.ofRows
private theorem box36653_4_gram168_run16_eq : (box36653_4_gram168_run8.bind (run row36653Orientation.signs 8 0x60846052405164806520541065a840864063a64364a0438040a6a083605265a8a364a643438040a6a685a083)) = box36653_4_gram168_run16 := by decide +kernel

private def box36653_4_gram168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram168_run16.bind (run row36653Orientation.signs 8 0x60846052405164806520541065a840864063a64364a0438040a6a083))).map Grid.toRows)
private def box36653_4_gram168_run24 : Option (Grid 11) := box36653_4_gram168_run24Rows.map Grid.ofRows
private theorem box36653_4_gram168_run24_eq : (box36653_4_gram168_run16.bind (run row36653Orientation.signs 8 0x60846052405164806520541065a840864063a64364a0438040a6a083)) = box36653_4_gram168_run24 := by decide +kernel

private def box36653_4_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram168_run24.bind (run row36653Orientation.signs 6 0x608460524051648065205410))).map Grid.toRows)
private def box36653_4_gram168_run32 : Option (Grid 11) := box36653_4_gram168_run32Rows.map Grid.ofRows
private theorem box36653_4_gram168_run32_eq : (box36653_4_gram168_run24.bind (run row36653Orientation.signs 6 0x608460524051648065205410)) = box36653_4_gram168_run32 := by decide +kernel

private theorem box36653_4_gram168_run : box36653_4_gram167_left.bind (run row36653Orientation.signs 38 0x60846052405164806520541065a840864063a64364a0438040a6a083605265a8a364a643438040a6a685a083a3606520a685a38460524051548043806520a05260524051548065a8a2854051) = box36653_4_gram168_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x60846052405164806520541065a840864063a64364a0438040a6a083605265a8a364a643438040a6a685a083a3606520a685a38460524051548043806520a05260524051548065a8a2854051 box36653_4_gram168_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x60846052405164806520541065a840864063a64364a0438040a6a083605265a8a364a643438040a6a685a083a3606520a685a3846052405154804380 box36653_4_gram168_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x60846052405164806520541065a840864063a64364a0438040a6a083605265a8a364a643438040a6a685a083 box36653_4_gram168_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x60846052405164806520541065a840864063a64364a0438040a6a083 box36653_4_gram168_run24_eq (box36653_4_gram168_run32_eq))))

def box36653_4_gram168 : Tree 11 := .close 38 0x60846052405164806520541065a840864063a64364a0438040a6a083605265a8a364a643438040a6a685a083a3606520a685a38460524051548043806520a05260524051548065a8a2854051
private theorem box36653_4_gram168_checked : box36653_4_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram167_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram168_run (by decide +kernel)

private def box36653_4_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram167_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_4_gram169_run0 : Option (Grid 11) := box36653_4_gram169_run0Rows.map Grid.ofRows
private theorem box36653_4_gram169_run0_eq : (box36653_4_gram167_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_4_gram169_run0 := by decide +kernel

private theorem box36653_4_gram169_run : box36653_4_gram167_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_4_gram169_run0 :=
  box36653_4_gram169_run0_eq

private def box36653_4_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram169_run0 0 0 0 8 (81023708771912) false).map Grid.toRows)
private def box36653_4_gram169_left : Option (Grid 11) := box36653_4_gram169_leftRows.map Grid.ofRows
private theorem box36653_4_gram169_left_eq : splitChild? row36653Orientation.signs box36653_4_gram169_run0 0 0 0 8 (81023708771912) false = box36653_4_gram169_left := by decide +kernel

private def box36653_4_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram169_run0 0 0 0 8 (81023708771912) true).map Grid.toRows)
private def box36653_4_gram169_right : Option (Grid 11) := box36653_4_gram169_rightRows.map Grid.ofRows
private theorem box36653_4_gram169_right_eq : splitChild? row36653Orientation.signs box36653_4_gram169_run0 0 0 0 8 (81023708771912) true = box36653_4_gram169_right := by decide +kernel

private def box36653_4_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram169_left.bind (run row36653Orientation.signs 8 0xa083a05243805310a285318082508150))).map Grid.toRows)
private def box36653_4_gram170_run0 : Option (Grid 11) := box36653_4_gram170_run0Rows.map Grid.ofRows
private theorem box36653_4_gram170_run0_eq : (box36653_4_gram169_left.bind (run row36653Orientation.signs 8 0xa083a05243805310a285318082508150)) = box36653_4_gram170_run0 := by decide +kernel

private theorem box36653_4_gram170_run : box36653_4_gram169_left.bind (run row36653Orientation.signs 8 0xa083a05243805310a285318082508150) = box36653_4_gram170_run0 :=
  box36653_4_gram170_run0_eq

private def box36653_4_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram170_run0 0 0 5 8 (-106655564436006) false).map Grid.toRows)
private def box36653_4_gram170_left : Option (Grid 11) := box36653_4_gram170_leftRows.map Grid.ofRows
private theorem box36653_4_gram170_left_eq : splitChild? row36653Orientation.signs box36653_4_gram170_run0 0 0 5 8 (-106655564436006) false = box36653_4_gram170_left := by decide +kernel

private def box36653_4_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram170_run0 0 0 5 8 (-106655564436006) true).map Grid.toRows)
private def box36653_4_gram170_right : Option (Grid 11) := box36653_4_gram170_rightRows.map Grid.ofRows
private theorem box36653_4_gram170_right_eq : splitChild? row36653Orientation.signs box36653_4_gram170_run0 0 0 5 8 (-106655564436006) true = box36653_4_gram170_right := by decide +kernel

private def box36653_4_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram170_left.bind (run row36653Orientation.signs 3 0xa083a340a085))).map Grid.toRows)
private def box36653_4_gram171_run0 : Option (Grid 11) := box36653_4_gram171_run0Rows.map Grid.ofRows
private theorem box36653_4_gram171_run0_eq : (box36653_4_gram170_left.bind (run row36653Orientation.signs 3 0xa083a340a085)) = box36653_4_gram171_run0 := by decide +kernel

private theorem box36653_4_gram171_run : box36653_4_gram170_left.bind (run row36653Orientation.signs 3 0xa083a340a085) = box36653_4_gram171_run0 :=
  box36653_4_gram171_run0_eq

def box36653_4_gram171 : Tree 11 := .close 3 0xa083a340a085
private theorem box36653_4_gram171_checked : box36653_4_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram170_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram171_run (by decide +kernel)

private def box36653_4_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram170_right.bind (run row36653Orientation.signs 8 0xa853a380a34053a8a386a685a08565824081538082508150))).map Grid.toRows)
private def box36653_4_gram172_run0 : Option (Grid 11) := box36653_4_gram172_run0Rows.map Grid.ofRows
private theorem box36653_4_gram172_run0_eq : (box36653_4_gram170_right.bind (run row36653Orientation.signs 8 0xa853a380a34053a8a386a685a08565824081538082508150)) = box36653_4_gram172_run0 := by decide +kernel

private def box36653_4_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram172_run0.bind (run row36653Orientation.signs 4 0xa853a380a34053a8))).map Grid.toRows)
private def box36653_4_gram172_run8 : Option (Grid 11) := box36653_4_gram172_run8Rows.map Grid.ofRows
private theorem box36653_4_gram172_run8_eq : (box36653_4_gram172_run0.bind (run row36653Orientation.signs 4 0xa853a380a34053a8)) = box36653_4_gram172_run8 := by decide +kernel

private theorem box36653_4_gram172_run : box36653_4_gram170_right.bind (run row36653Orientation.signs 12 0xa853a380a34053a8a386a685a08565824081538082508150) = box36653_4_gram172_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa853a380a34053a8a386a685a08565824081538082508150 box36653_4_gram172_run0_eq (box36653_4_gram172_run8_eq)

def box36653_4_gram172 : Tree 11 := .close 12 0xa853a380a34053a8a386a685a08565824081538082508150
private theorem box36653_4_gram172_checked : box36653_4_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram170_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram172_run (by decide +kernel)

def box36653_4_gram170 : Tree 11 := .split 8 0xa083a05243805310a285318082508150 5 8 (-106655564436006) box36653_4_gram171 box36653_4_gram172
private theorem box36653_4_gram170_checked : box36653_4_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram169_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram170_run box36653_4_gram170_left_eq box36653_4_gram170_right_eq box36653_4_gram171_checked box36653_4_gram172_checked

private def box36653_4_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram169_right.bind (run row36653Orientation.signs 8 0x8064605240526531543142316480316053a840a64286a6856184a08360526431652061204210a05260524380531065a8a285a38461846483a643405154804380318082508150))).map Grid.toRows)
private def box36653_4_gram173_run0 : Option (Grid 11) := box36653_4_gram173_run0Rows.map Grid.ofRows
private theorem box36653_4_gram173_run0_eq : (box36653_4_gram169_right.bind (run row36653Orientation.signs 8 0x8064605240526531543142316480316053a840a64286a6856184a08360526431652061204210a05260524380531065a8a285a38461846483a643405154804380318082508150)) = box36653_4_gram173_run0 := by decide +kernel

private def box36653_4_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram173_run0.bind (run row36653Orientation.signs 8 0x8064605240526531543142316480316053a840a64286a6856184a08360526431652061204210a05260524380531065a8a285a3846184))).map Grid.toRows)
private def box36653_4_gram173_run8 : Option (Grid 11) := box36653_4_gram173_run8Rows.map Grid.ofRows
private theorem box36653_4_gram173_run8_eq : (box36653_4_gram173_run0.bind (run row36653Orientation.signs 8 0x8064605240526531543142316480316053a840a64286a6856184a08360526431652061204210a05260524380531065a8a285a3846184)) = box36653_4_gram173_run8 := by decide +kernel

private def box36653_4_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram173_run8.bind (run row36653Orientation.signs 8 0x8064605240526531543142316480316053a840a64286a6856184a08360526431652061204210))).map Grid.toRows)
private def box36653_4_gram173_run16 : Option (Grid 11) := box36653_4_gram173_run16Rows.map Grid.ofRows
private theorem box36653_4_gram173_run16_eq : (box36653_4_gram173_run8.bind (run row36653Orientation.signs 8 0x8064605240526531543142316480316053a840a64286a6856184a08360526431652061204210)) = box36653_4_gram173_run16 := by decide +kernel

private def box36653_4_gram173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram173_run16.bind (run row36653Orientation.signs 8 0x8064605240526531543142316480316053a840a64286))).map Grid.toRows)
private def box36653_4_gram173_run24 : Option (Grid 11) := box36653_4_gram173_run24Rows.map Grid.ofRows
private theorem box36653_4_gram173_run24_eq : (box36653_4_gram173_run16.bind (run row36653Orientation.signs 8 0x8064605240526531543142316480316053a840a64286)) = box36653_4_gram173_run24 := by decide +kernel

private def box36653_4_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram173_run24.bind (run row36653Orientation.signs 3 0x806460524052))).map Grid.toRows)
private def box36653_4_gram173_run32 : Option (Grid 11) := box36653_4_gram173_run32Rows.map Grid.ofRows
private theorem box36653_4_gram173_run32_eq : (box36653_4_gram173_run24.bind (run row36653Orientation.signs 3 0x806460524052)) = box36653_4_gram173_run32 := by decide +kernel

private theorem box36653_4_gram173_run : box36653_4_gram169_right.bind (run row36653Orientation.signs 35 0x8064605240526531543142316480316053a840a64286a6856184a08360526431652061204210a05260524380531065a8a285a38461846483a643405154804380318082508150) = box36653_4_gram173_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x8064605240526531543142316480316053a840a64286a6856184a08360526431652061204210a05260524380531065a8a285a38461846483a643405154804380318082508150 box36653_4_gram173_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x8064605240526531543142316480316053a840a64286a6856184a08360526431652061204210a05260524380531065a8a285a3846184 box36653_4_gram173_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x8064605240526531543142316480316053a840a64286a6856184a08360526431652061204210 box36653_4_gram173_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x8064605240526531543142316480316053a840a64286 box36653_4_gram173_run24_eq (box36653_4_gram173_run32_eq))))

def box36653_4_gram173 : Tree 11 := .close 35 0x8064605240526531543142316480316053a840a64286a6856184a08360526431652061204210a05260524380531065a8a285a38461846483a643405154804380318082508150
private theorem box36653_4_gram173_checked : box36653_4_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram169_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram173_run (by decide +kernel)

def box36653_4_gram169 : Tree 11 := .split 1 0x4051 0 8 (81023708771912) box36653_4_gram170 box36653_4_gram173
private theorem box36653_4_gram169_checked : box36653_4_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram167_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram169_run box36653_4_gram169_left_eq box36653_4_gram169_right_eq box36653_4_gram170_checked box36653_4_gram173_checked

def box36653_4_gram167 : Tree 11 := .split 0 0x0 5 8 (-119471492268052) box36653_4_gram168 box36653_4_gram169
private theorem box36653_4_gram167_checked : box36653_4_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram163_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram167_run box36653_4_gram167_left_eq box36653_4_gram167_right_eq box36653_4_gram168_checked box36653_4_gram169_checked

def box36653_4_gram163 : Tree 11 := .split 1 0x2150 0 8 (68207780939866) box36653_4_gram164 box36653_4_gram167
private theorem box36653_4_gram163_checked : box36653_4_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram162_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram163_run box36653_4_gram163_left_eq box36653_4_gram163_right_eq box36653_4_gram164_checked box36653_4_gram167_checked

private theorem box36653_4_gram174_run : box36653_4_gram162_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram162_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram162_right

private def box36653_4_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram162_right 0 0 0 8 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram174_left : Option (Grid 11) := box36653_4_gram174_leftRows.map Grid.ofRows
private theorem box36653_4_gram174_left_eq : splitChild? row36653Orientation.signs box36653_4_gram162_right 0 0 0 8 (68207780939866) false = box36653_4_gram174_left := by decide +kernel

private def box36653_4_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram162_right 0 0 0 8 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram174_right : Option (Grid 11) := box36653_4_gram174_rightRows.map Grid.ofRows
private theorem box36653_4_gram174_right_eq : splitChild? row36653Orientation.signs box36653_4_gram162_right 0 0 0 8 (68207780939866) true = box36653_4_gram174_right := by decide +kernel

private theorem box36653_4_gram175_run : box36653_4_gram174_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram174_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram174_left

private def box36653_4_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram174_left 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram175_left : Option (Grid 11) := box36653_4_gram175_leftRows.map Grid.ofRows
private theorem box36653_4_gram175_left_eq : splitChild? row36653Orientation.signs box36653_4_gram174_left 0 0 5 8 (-119471492268052) false = box36653_4_gram175_left := by decide +kernel

private def box36653_4_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram174_left 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram175_right : Option (Grid 11) := box36653_4_gram175_rightRows.map Grid.ofRows
private theorem box36653_4_gram175_right_eq : splitChild? row36653Orientation.signs box36653_4_gram174_left 0 0 5 8 (-119471492268052) true = box36653_4_gram175_right := by decide +kernel

private def box36653_4_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram175_left.bind (run row36653Orientation.signs 8 0x605240515480652040a6a386a685a0836052405154806520a386a685605240515480652060526520a0526052405165a8a285))).map Grid.toRows)
private def box36653_4_gram176_run0 : Option (Grid 11) := box36653_4_gram176_run0Rows.map Grid.ofRows
private theorem box36653_4_gram176_run0_eq : (box36653_4_gram175_left.bind (run row36653Orientation.signs 8 0x605240515480652040a6a386a685a0836052405154806520a386a685605240515480652060526520a0526052405165a8a285)) = box36653_4_gram176_run0 := by decide +kernel

private def box36653_4_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram176_run0.bind (run row36653Orientation.signs 8 0x605240515480652040a6a386a685a0836052405154806520a386a685605240515480))).map Grid.toRows)
private def box36653_4_gram176_run8 : Option (Grid 11) := box36653_4_gram176_run8Rows.map Grid.ofRows
private theorem box36653_4_gram176_run8_eq : (box36653_4_gram176_run0.bind (run row36653Orientation.signs 8 0x605240515480652040a6a386a685a0836052405154806520a386a685605240515480)) = box36653_4_gram176_run8 := by decide +kernel

private def box36653_4_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram176_run8.bind (run row36653Orientation.signs 8 0x605240515480652040a6a386a685a0836052))).map Grid.toRows)
private def box36653_4_gram176_run16 : Option (Grid 11) := box36653_4_gram176_run16Rows.map Grid.ofRows
private theorem box36653_4_gram176_run16_eq : (box36653_4_gram176_run8.bind (run row36653Orientation.signs 8 0x605240515480652040a6a386a685a0836052)) = box36653_4_gram176_run16 := by decide +kernel

private def box36653_4_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram176_run16.bind (run row36653Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36653_4_gram176_run24 : Option (Grid 11) := box36653_4_gram176_run24Rows.map Grid.ofRows
private theorem box36653_4_gram176_run24_eq : (box36653_4_gram176_run16.bind (run row36653Orientation.signs 1 0x6052)) = box36653_4_gram176_run24 := by decide +kernel

private theorem box36653_4_gram176_run : box36653_4_gram175_left.bind (run row36653Orientation.signs 25 0x605240515480652040a6a386a685a0836052405154806520a386a685605240515480652060526520a0526052405165a8a285) = box36653_4_gram176_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x605240515480652040a6a386a685a0836052405154806520a386a685605240515480652060526520a0526052405165a8a285 box36653_4_gram176_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x605240515480652040a6a386a685a0836052405154806520a386a685605240515480 box36653_4_gram176_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x605240515480652040a6a386a685a0836052 box36653_4_gram176_run16_eq (box36653_4_gram176_run24_eq)))

private def box36653_4_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram176_run24 0 0 0 5 (183551131428281) false).map Grid.toRows)
private def box36653_4_gram176_left : Option (Grid 11) := box36653_4_gram176_leftRows.map Grid.ofRows
private theorem box36653_4_gram176_left_eq : splitChild? row36653Orientation.signs box36653_4_gram176_run24 0 0 0 5 (183551131428281) false = box36653_4_gram176_left := by decide +kernel

private def box36653_4_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram176_run24 0 0 0 5 (183551131428281) true).map Grid.toRows)
private def box36653_4_gram176_right : Option (Grid 11) := box36653_4_gram176_rightRows.map Grid.ofRows
private theorem box36653_4_gram176_right_eq : splitChild? row36653Orientation.signs box36653_4_gram176_run24 0 0 0 5 (183551131428281) true = box36653_4_gram176_right := by decide +kernel

private def box36653_4_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram176_left.bind (run row36653Orientation.signs 8 0x408660526431438031606520612065106184605264a031808150215065206120))).map Grid.toRows)
private def box36653_4_gram177_run0 : Option (Grid 11) := box36653_4_gram177_run0Rows.map Grid.ofRows
private theorem box36653_4_gram177_run0_eq : (box36653_4_gram176_left.bind (run row36653Orientation.signs 8 0x408660526431438031606520612065106184605264a031808150215065206120)) = box36653_4_gram177_run0 := by decide +kernel

private def box36653_4_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram177_run0.bind (run row36653Orientation.signs 8 0x40866052643143803160652061206510))).map Grid.toRows)
private def box36653_4_gram177_run8 : Option (Grid 11) := box36653_4_gram177_run8Rows.map Grid.ofRows
private theorem box36653_4_gram177_run8_eq : (box36653_4_gram177_run0.bind (run row36653Orientation.signs 8 0x40866052643143803160652061206510)) = box36653_4_gram177_run8 := by decide +kernel

private theorem box36653_4_gram177_run : box36653_4_gram176_left.bind (run row36653Orientation.signs 16 0x408660526431438031606520612065106184605264a031808150215065206120) = box36653_4_gram177_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x408660526431438031606520612065106184605264a031808150215065206120 box36653_4_gram177_run0_eq (box36653_4_gram177_run8_eq)

def box36653_4_gram177 : Tree 11 := .close 16 0x408660526431438031606520612065106184605264a031808150215065206120
private theorem box36653_4_gram177_checked : box36653_4_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram176_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram177_run (by decide +kernel)

private def box36653_4_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram176_right.bind (run row36653Orientation.signs 8 0x1054546340515041438053606520541053a840866084a3546052405143805360643065205320541053a843a640a6a386a685a08360524051548043806520))).map Grid.toRows)
private def box36653_4_gram178_run0 : Option (Grid 11) := box36653_4_gram178_run0Rows.map Grid.ofRows
private theorem box36653_4_gram178_run0_eq : (box36653_4_gram176_right.bind (run row36653Orientation.signs 8 0x1054546340515041438053606520541053a840866084a3546052405143805360643065205320541053a843a640a6a386a685a08360524051548043806520)) = box36653_4_gram178_run0 := by decide +kernel

private def box36653_4_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram178_run0.bind (run row36653Orientation.signs 8 0x1054546340515041438053606520541053a840866084a3546052405143805360643065205320541053a843a640a6))).map Grid.toRows)
private def box36653_4_gram178_run8 : Option (Grid 11) := box36653_4_gram178_run8Rows.map Grid.ofRows
private theorem box36653_4_gram178_run8_eq : (box36653_4_gram178_run0.bind (run row36653Orientation.signs 8 0x1054546340515041438053606520541053a840866084a3546052405143805360643065205320541053a843a640a6)) = box36653_4_gram178_run8 := by decide +kernel

private def box36653_4_gram178_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram178_run8.bind (run row36653Orientation.signs 8 0x1054546340515041438053606520541053a840866084a354605240514380))).map Grid.toRows)
private def box36653_4_gram178_run16 : Option (Grid 11) := box36653_4_gram178_run16Rows.map Grid.ofRows
private theorem box36653_4_gram178_run16_eq : (box36653_4_gram178_run8.bind (run row36653Orientation.signs 8 0x1054546340515041438053606520541053a840866084a354605240514380)) = box36653_4_gram178_run16 := by decide +kernel

private def box36653_4_gram178_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram178_run16.bind (run row36653Orientation.signs 7 0x1054546340515041438053606520))).map Grid.toRows)
private def box36653_4_gram178_run24 : Option (Grid 11) := box36653_4_gram178_run24Rows.map Grid.ofRows
private theorem box36653_4_gram178_run24_eq : (box36653_4_gram178_run16.bind (run row36653Orientation.signs 7 0x1054546340515041438053606520)) = box36653_4_gram178_run24 := by decide +kernel

private theorem box36653_4_gram178_run : box36653_4_gram176_right.bind (run row36653Orientation.signs 31 0x1054546340515041438053606520541053a840866084a3546052405143805360643065205320541053a843a640a6a386a685a08360524051548043806520) = box36653_4_gram178_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x1054546340515041438053606520541053a840866084a3546052405143805360643065205320541053a843a640a6a386a685a08360524051548043806520 box36653_4_gram178_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x1054546340515041438053606520541053a840866084a3546052405143805360643065205320541053a843a640a6 box36653_4_gram178_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x1054546340515041438053606520541053a840866084a354605240514380 box36653_4_gram178_run16_eq (box36653_4_gram178_run24_eq)))

def box36653_4_gram178 : Tree 11 := .close 31 0x1054546340515041438053606520541053a840866084a3546052405143805360643065205320541053a843a640a6a386a685a08360524051548043806520
private theorem box36653_4_gram178_checked : box36653_4_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram176_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram178_run (by decide +kernel)

def box36653_4_gram176 : Tree 11 := .split 25 0x605240515480652040a6a386a685a0836052405154806520a386a685605240515480652060526520a0526052405165a8a285 0 5 (183551131428281) box36653_4_gram177 box36653_4_gram178
private theorem box36653_4_gram176_checked : box36653_4_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram175_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram176_run box36653_4_gram176_left_eq box36653_4_gram176_right_eq box36653_4_gram177_checked box36653_4_gram178_checked

private theorem box36653_4_gram179_run : box36653_4_gram175_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram175_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram175_right

private def box36653_4_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram175_right 0 0 0 5 (183551131428281) false).map Grid.toRows)
private def box36653_4_gram179_left : Option (Grid 11) := box36653_4_gram179_leftRows.map Grid.ofRows
private theorem box36653_4_gram179_left_eq : splitChild? row36653Orientation.signs box36653_4_gram175_right 0 0 0 5 (183551131428281) false = box36653_4_gram179_left := by decide +kernel

private def box36653_4_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram175_right 0 0 0 5 (183551131428281) true).map Grid.toRows)
private def box36653_4_gram179_right : Option (Grid 11) := box36653_4_gram179_rightRows.map Grid.ofRows
private theorem box36653_4_gram179_right_eq : splitChild? row36653Orientation.signs box36653_4_gram175_right 0 0 0 5 (183551131428281) true = box36653_4_gram179_right := by decide +kernel

private def box36653_4_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram179_left.bind (run row36653Orientation.signs 8 0x80a5a085a083805353a8a365a0525380531053a8a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_4_gram180_run0 : Option (Grid 11) := box36653_4_gram180_run0Rows.map Grid.ofRows
private theorem box36653_4_gram180_run0_eq : (box36653_4_gram179_left.bind (run row36653Orientation.signs 8 0x80a5a085a083805353a8a365a0525380531053a8a386a685a2856582318082508150)) = box36653_4_gram180_run0 := by decide +kernel

private def box36653_4_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram180_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083805353a8a365a05253805310))).map Grid.toRows)
private def box36653_4_gram180_run8 : Option (Grid 11) := box36653_4_gram180_run8Rows.map Grid.ofRows
private theorem box36653_4_gram180_run8_eq : (box36653_4_gram180_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083805353a8a365a05253805310)) = box36653_4_gram180_run8 := by decide +kernel

private def box36653_4_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram180_run8.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_4_gram180_run16 : Option (Grid 11) := box36653_4_gram180_run16Rows.map Grid.ofRows
private theorem box36653_4_gram180_run16_eq : (box36653_4_gram180_run8.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_4_gram180_run16 := by decide +kernel

private theorem box36653_4_gram180_run : box36653_4_gram179_left.bind (run row36653Orientation.signs 17 0x80a5a085a083805353a8a365a0525380531053a8a386a685a2856582318082508150) = box36653_4_gram180_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x80a5a085a083805353a8a365a0525380531053a8a386a685a2856582318082508150 box36653_4_gram180_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x80a5a085a083805353a8a365a05253805310 box36653_4_gram180_run8_eq (box36653_4_gram180_run16_eq))

def box36653_4_gram180 : Tree 11 := .close 17 0x80a5a085a083805353a8a365a0525380531053a8a386a685a2856582318082508150
private theorem box36653_4_gram180_checked : box36653_4_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram179_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram180_run (by decide +kernel)

private def box36653_4_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram179_right.bind (run row36653Orientation.signs 4 0x5310318081502150))).map Grid.toRows)
private def box36653_4_gram181_run0 : Option (Grid 11) := box36653_4_gram181_run0Rows.map Grid.ofRows
private theorem box36653_4_gram181_run0_eq : (box36653_4_gram179_right.bind (run row36653Orientation.signs 4 0x5310318081502150)) = box36653_4_gram181_run0 := by decide +kernel

private theorem box36653_4_gram181_run : box36653_4_gram179_right.bind (run row36653Orientation.signs 4 0x5310318081502150) = box36653_4_gram181_run0 :=
  box36653_4_gram181_run0_eq

private def box36653_4_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram181_run0 0 0 5 8 (-106655564436006) false).map Grid.toRows)
private def box36653_4_gram181_left : Option (Grid 11) := box36653_4_gram181_leftRows.map Grid.ofRows
private theorem box36653_4_gram181_left_eq : splitChild? row36653Orientation.signs box36653_4_gram181_run0 0 0 5 8 (-106655564436006) false = box36653_4_gram181_left := by decide +kernel

private def box36653_4_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram181_run0 0 0 5 8 (-106655564436006) true).map Grid.toRows)
private def box36653_4_gram181_right : Option (Grid 11) := box36653_4_gram181_rightRows.map Grid.ofRows
private theorem box36653_4_gram181_right_eq : splitChild? row36653Orientation.signs box36653_4_gram181_run0 0 0 5 8 (-106655564436006) true = box36653_4_gram181_right := by decide +kernel

private def box36653_4_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram181_left.bind (run row36653Orientation.signs 8 0x612060a46184a083816260323261405164a0a68054806120a085a3656184a052605240515380531065a864a8a685a2856582318082508150))).map Grid.toRows)
private def box36653_4_gram182_run0 : Option (Grid 11) := box36653_4_gram182_run0Rows.map Grid.ofRows
private theorem box36653_4_gram182_run0_eq : (box36653_4_gram181_left.bind (run row36653Orientation.signs 8 0x612060a46184a083816260323261405164a0a68054806120a085a3656184a052605240515380531065a864a8a685a2856582318082508150)) = box36653_4_gram182_run0 := by decide +kernel

private def box36653_4_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram182_run0.bind (run row36653Orientation.signs 8 0x612060a46184a083816260323261405164a0a68054806120a085a3656184a0526052405153805310))).map Grid.toRows)
private def box36653_4_gram182_run8 : Option (Grid 11) := box36653_4_gram182_run8Rows.map Grid.ofRows
private theorem box36653_4_gram182_run8_eq : (box36653_4_gram182_run0.bind (run row36653Orientation.signs 8 0x612060a46184a083816260323261405164a0a68054806120a085a3656184a0526052405153805310)) = box36653_4_gram182_run8 := by decide +kernel

private def box36653_4_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram182_run8.bind (run row36653Orientation.signs 8 0x612060a46184a083816260323261405164a0a68054806120))).map Grid.toRows)
private def box36653_4_gram182_run16 : Option (Grid 11) := box36653_4_gram182_run16Rows.map Grid.ofRows
private theorem box36653_4_gram182_run16_eq : (box36653_4_gram182_run8.bind (run row36653Orientation.signs 8 0x612060a46184a083816260323261405164a0a68054806120)) = box36653_4_gram182_run16 := by decide +kernel

private def box36653_4_gram182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram182_run16.bind (run row36653Orientation.signs 4 0x612060a46184a083))).map Grid.toRows)
private def box36653_4_gram182_run24 : Option (Grid 11) := box36653_4_gram182_run24Rows.map Grid.ofRows
private theorem box36653_4_gram182_run24_eq : (box36653_4_gram182_run16.bind (run row36653Orientation.signs 4 0x612060a46184a083)) = box36653_4_gram182_run24 := by decide +kernel

private theorem box36653_4_gram182_run : box36653_4_gram181_left.bind (run row36653Orientation.signs 28 0x612060a46184a083816260323261405164a0a68054806120a085a3656184a052605240515380531065a864a8a685a2856582318082508150) = box36653_4_gram182_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x612060a46184a083816260323261405164a0a68054806120a085a3656184a052605240515380531065a864a8a685a2856582318082508150 box36653_4_gram182_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x612060a46184a083816260323261405164a0a68054806120a085a3656184a0526052405153805310 box36653_4_gram182_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x612060a46184a083816260323261405164a0a68054806120 box36653_4_gram182_run16_eq (box36653_4_gram182_run24_eq)))

def box36653_4_gram182 : Tree 11 := .close 28 0x612060a46184a083816260323261405164a0a68054806120a085a3656184a052605240515380531065a864a8a685a2856582318082508150
private theorem box36653_4_gram182_checked : box36653_4_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram181_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram182_run (by decide +kernel)

private def box36653_4_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram181_right.bind (run row36653Orientation.signs 8 0x5061605165316521632132606520612053a8a36560a46184a0836453a05260525480438053a8a386a685a28565824081538082508150))).map Grid.toRows)
private def box36653_4_gram183_run0 : Option (Grid 11) := box36653_4_gram183_run0Rows.map Grid.ofRows
private theorem box36653_4_gram183_run0_eq : (box36653_4_gram181_right.bind (run row36653Orientation.signs 8 0x5061605165316521632132606520612053a8a36560a46184a0836453a05260525480438053a8a386a685a28565824081538082508150)) = box36653_4_gram183_run0 := by decide +kernel

private def box36653_4_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram183_run0.bind (run row36653Orientation.signs 8 0x5061605165316521632132606520612053a8a36560a46184a0836453a05260525480438053a8))).map Grid.toRows)
private def box36653_4_gram183_run8 : Option (Grid 11) := box36653_4_gram183_run8Rows.map Grid.ofRows
private theorem box36653_4_gram183_run8_eq : (box36653_4_gram183_run0.bind (run row36653Orientation.signs 8 0x5061605165316521632132606520612053a8a36560a46184a0836453a05260525480438053a8)) = box36653_4_gram183_run8 := by decide +kernel

private def box36653_4_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram183_run8.bind (run row36653Orientation.signs 8 0x5061605165316521632132606520612053a8a36560a4))).map Grid.toRows)
private def box36653_4_gram183_run16 : Option (Grid 11) := box36653_4_gram183_run16Rows.map Grid.ofRows
private theorem box36653_4_gram183_run16_eq : (box36653_4_gram183_run8.bind (run row36653Orientation.signs 8 0x5061605165316521632132606520612053a8a36560a4)) = box36653_4_gram183_run16 := by decide +kernel

private def box36653_4_gram183_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram183_run16.bind (run row36653Orientation.signs 3 0x506160516531))).map Grid.toRows)
private def box36653_4_gram183_run24 : Option (Grid 11) := box36653_4_gram183_run24Rows.map Grid.ofRows
private theorem box36653_4_gram183_run24_eq : (box36653_4_gram183_run16.bind (run row36653Orientation.signs 3 0x506160516531)) = box36653_4_gram183_run24 := by decide +kernel

private theorem box36653_4_gram183_run : box36653_4_gram181_right.bind (run row36653Orientation.signs 27 0x5061605165316521632132606520612053a8a36560a46184a0836453a05260525480438053a8a386a685a28565824081538082508150) = box36653_4_gram183_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x5061605165316521632132606520612053a8a36560a46184a0836453a05260525480438053a8a386a685a28565824081538082508150 box36653_4_gram183_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x5061605165316521632132606520612053a8a36560a46184a0836453a05260525480438053a8 box36653_4_gram183_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x5061605165316521632132606520612053a8a36560a4 box36653_4_gram183_run16_eq (box36653_4_gram183_run24_eq)))

def box36653_4_gram183 : Tree 11 := .close 27 0x5061605165316521632132606520612053a8a36560a46184a0836453a05260525480438053a8a386a685a28565824081538082508150
private theorem box36653_4_gram183_checked : box36653_4_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram181_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram183_run (by decide +kernel)

def box36653_4_gram181 : Tree 11 := .split 4 0x5310318081502150 5 8 (-106655564436006) box36653_4_gram182 box36653_4_gram183
private theorem box36653_4_gram181_checked : box36653_4_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram179_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram181_run box36653_4_gram181_left_eq box36653_4_gram181_right_eq box36653_4_gram182_checked box36653_4_gram183_checked

def box36653_4_gram179 : Tree 11 := .split 0 0x0 0 5 (183551131428281) box36653_4_gram180 box36653_4_gram181
private theorem box36653_4_gram179_checked : box36653_4_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram175_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram179_run box36653_4_gram179_left_eq box36653_4_gram179_right_eq box36653_4_gram180_checked box36653_4_gram181_checked

def box36653_4_gram175 : Tree 11 := .split 0 0x0 5 8 (-119471492268052) box36653_4_gram176 box36653_4_gram179
private theorem box36653_4_gram175_checked : box36653_4_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram174_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram175_run box36653_4_gram175_left_eq box36653_4_gram175_right_eq box36653_4_gram176_checked box36653_4_gram179_checked

private def box36653_4_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram174_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_4_gram184_run0 : Option (Grid 11) := box36653_4_gram184_run0Rows.map Grid.ofRows
private theorem box36653_4_gram184_run0_eq : (box36653_4_gram174_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_4_gram184_run0 := by decide +kernel

private theorem box36653_4_gram184_run : box36653_4_gram174_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_4_gram184_run0 :=
  box36653_4_gram184_run0_eq

private def box36653_4_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram184_run0 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram184_left : Option (Grid 11) := box36653_4_gram184_leftRows.map Grid.ofRows
private theorem box36653_4_gram184_left_eq : splitChild? row36653Orientation.signs box36653_4_gram184_run0 0 0 5 8 (-119471492268052) false = box36653_4_gram184_left := by decide +kernel

private def box36653_4_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram184_run0 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram184_right : Option (Grid 11) := box36653_4_gram184_rightRows.map Grid.ofRows
private theorem box36653_4_gram184_right_eq : splitChild? row36653Orientation.signs box36653_4_gram184_run0 0 0 5 8 (-119471492268052) true = box36653_4_gram184_right := by decide +kernel

private def box36653_4_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram184_left.bind (run row36653Orientation.signs 8 0x40866084406360526430652065a8a6436052405154804380652065a8a64360524051548043804085405165805480))).map Grid.toRows)
private def box36653_4_gram185_run0 : Option (Grid 11) := box36653_4_gram185_run0Rows.map Grid.ofRows
private theorem box36653_4_gram185_run0_eq : (box36653_4_gram184_left.bind (run row36653Orientation.signs 8 0x40866084406360526430652065a8a6436052405154804380652065a8a64360524051548043804085405165805480)) = box36653_4_gram185_run0 := by decide +kernel

private def box36653_4_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram185_run0.bind (run row36653Orientation.signs 8 0x40866084406360526430652065a8a6436052405154804380652065a8a643))).map Grid.toRows)
private def box36653_4_gram185_run8 : Option (Grid 11) := box36653_4_gram185_run8Rows.map Grid.ofRows
private theorem box36653_4_gram185_run8_eq : (box36653_4_gram185_run0.bind (run row36653Orientation.signs 8 0x40866084406360526430652065a8a6436052405154804380652065a8a643)) = box36653_4_gram185_run8 := by decide +kernel

private def box36653_4_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram185_run8.bind (run row36653Orientation.signs 7 0x40866084406360526430652065a8))).map Grid.toRows)
private def box36653_4_gram185_run16 : Option (Grid 11) := box36653_4_gram185_run16Rows.map Grid.ofRows
private theorem box36653_4_gram185_run16_eq : (box36653_4_gram185_run8.bind (run row36653Orientation.signs 7 0x40866084406360526430652065a8)) = box36653_4_gram185_run16 := by decide +kernel

private theorem box36653_4_gram185_run : box36653_4_gram184_left.bind (run row36653Orientation.signs 23 0x40866084406360526430652065a8a6436052405154804380652065a8a64360524051548043804085405165805480) = box36653_4_gram185_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x40866084406360526430652065a8a6436052405154804380652065a8a64360524051548043804085405165805480 box36653_4_gram185_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x40866084406360526430652065a8a6436052405154804380652065a8a643 box36653_4_gram185_run8_eq (box36653_4_gram185_run16_eq))

def box36653_4_gram185 : Tree 11 := .close 23 0x40866084406360526430652065a8a6436052405154804380652065a8a64360524051548043804085405165805480
private theorem box36653_4_gram185_checked : box36653_4_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram184_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram185_run (by decide +kernel)

private theorem box36653_4_gram186_run : box36653_4_gram184_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram184_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram184_right

private def box36653_4_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram184_right 0 0 0 5 (183551131428281) false).map Grid.toRows)
private def box36653_4_gram186_left : Option (Grid 11) := box36653_4_gram186_leftRows.map Grid.ofRows
private theorem box36653_4_gram186_left_eq : splitChild? row36653Orientation.signs box36653_4_gram184_right 0 0 0 5 (183551131428281) false = box36653_4_gram186_left := by decide +kernel

private def box36653_4_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram184_right 0 0 0 5 (183551131428281) true).map Grid.toRows)
private def box36653_4_gram186_right : Option (Grid 11) := box36653_4_gram186_rightRows.map Grid.ofRows
private theorem box36653_4_gram186_right_eq : splitChild? row36653Orientation.signs box36653_4_gram184_right 0 0 0 5 (183551131428281) true = box36653_4_gram186_right := by decide +kernel

private def box36653_4_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram186_left.bind (run row36653Orientation.signs 8 0x61846483438061204051548032606032405154804051548053103210318081502150))).map Grid.toRows)
private def box36653_4_gram187_run0 : Option (Grid 11) := box36653_4_gram187_run0Rows.map Grid.ofRows
private theorem box36653_4_gram187_run0_eq : (box36653_4_gram186_left.bind (run row36653Orientation.signs 8 0x61846483438061204051548032606032405154804051548053103210318081502150)) = box36653_4_gram187_run0 := by decide +kernel

private def box36653_4_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram187_run0.bind (run row36653Orientation.signs 8 0x618464834380612040515480326060324051))).map Grid.toRows)
private def box36653_4_gram187_run8 : Option (Grid 11) := box36653_4_gram187_run8Rows.map Grid.ofRows
private theorem box36653_4_gram187_run8_eq : (box36653_4_gram187_run0.bind (run row36653Orientation.signs 8 0x618464834380612040515480326060324051)) = box36653_4_gram187_run8 := by decide +kernel

private def box36653_4_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram187_run8.bind (run row36653Orientation.signs 1 0x6184))).map Grid.toRows)
private def box36653_4_gram187_run16 : Option (Grid 11) := box36653_4_gram187_run16Rows.map Grid.ofRows
private theorem box36653_4_gram187_run16_eq : (box36653_4_gram187_run8.bind (run row36653Orientation.signs 1 0x6184)) = box36653_4_gram187_run16 := by decide +kernel

private theorem box36653_4_gram187_run : box36653_4_gram186_left.bind (run row36653Orientation.signs 17 0x61846483438061204051548032606032405154804051548053103210318081502150) = box36653_4_gram187_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x61846483438061204051548032606032405154804051548053103210318081502150 box36653_4_gram187_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x618464834380612040515480326060324051 box36653_4_gram187_run8_eq (box36653_4_gram187_run16_eq))

private def box36653_4_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram187_run16 0 0 0 8 (81023708771912) false).map Grid.toRows)
private def box36653_4_gram187_left : Option (Grid 11) := box36653_4_gram187_leftRows.map Grid.ofRows
private theorem box36653_4_gram187_left_eq : splitChild? row36653Orientation.signs box36653_4_gram187_run16 0 0 0 8 (81023708771912) false = box36653_4_gram187_left := by decide +kernel

private def box36653_4_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram187_run16 0 0 0 8 (81023708771912) true).map Grid.toRows)
private def box36653_4_gram187_right : Option (Grid 11) := box36653_4_gram187_rightRows.map Grid.ofRows
private theorem box36653_4_gram187_right_eq : splitChild? row36653Orientation.signs box36653_4_gram187_run16 0 0 0 8 (81023708771912) true = box36653_4_gram187_right := by decide +kernel

private def box36653_4_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram187_left.bind (run row36653Orientation.signs 8 0x80328261326182416120428661846032326164314231438032106184645365824081538043803180825081504210))).map Grid.toRows)
private def box36653_4_gram188_run0 : Option (Grid 11) := box36653_4_gram188_run0Rows.map Grid.ofRows
private theorem box36653_4_gram188_run0_eq : (box36653_4_gram187_left.bind (run row36653Orientation.signs 8 0x80328261326182416120428661846032326164314231438032106184645365824081538043803180825081504210)) = box36653_4_gram188_run0 := by decide +kernel

private def box36653_4_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram188_run0.bind (run row36653Orientation.signs 8 0x803282613261824161204286618460323261643142314380321061846453))).map Grid.toRows)
private def box36653_4_gram188_run8 : Option (Grid 11) := box36653_4_gram188_run8Rows.map Grid.ofRows
private theorem box36653_4_gram188_run8_eq : (box36653_4_gram188_run0.bind (run row36653Orientation.signs 8 0x803282613261824161204286618460323261643142314380321061846453)) = box36653_4_gram188_run8 := by decide +kernel

private def box36653_4_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram188_run8.bind (run row36653Orientation.signs 7 0x8032826132618241612042866184))).map Grid.toRows)
private def box36653_4_gram188_run16 : Option (Grid 11) := box36653_4_gram188_run16Rows.map Grid.ofRows
private theorem box36653_4_gram188_run16_eq : (box36653_4_gram188_run8.bind (run row36653Orientation.signs 7 0x8032826132618241612042866184)) = box36653_4_gram188_run16 := by decide +kernel

private theorem box36653_4_gram188_run : box36653_4_gram187_left.bind (run row36653Orientation.signs 23 0x80328261326182416120428661846032326164314231438032106184645365824081538043803180825081504210) = box36653_4_gram188_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x80328261326182416120428661846032326164314231438032106184645365824081538043803180825081504210 box36653_4_gram188_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x803282613261824161204286618460323261643142314380321061846453 box36653_4_gram188_run8_eq (box36653_4_gram188_run16_eq))

def box36653_4_gram188 : Tree 11 := .close 23 0x80328261326182416120428661846032326164314231438032106184645365824081538043803180825081504210
private theorem box36653_4_gram188_checked : box36653_4_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram187_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram188_run (by decide +kernel)

private def box36653_4_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram187_right.bind (run row36653Orientation.signs 8 0x6153614365823162615231428241653142314321538043805310321053a84286a38461844051643154315480538043803180825081504210))).map Grid.toRows)
private def box36653_4_gram189_run0 : Option (Grid 11) := box36653_4_gram189_run0Rows.map Grid.ofRows
private theorem box36653_4_gram189_run0_eq : (box36653_4_gram187_right.bind (run row36653Orientation.signs 8 0x6153614365823162615231428241653142314321538043805310321053a84286a38461844051643154315480538043803180825081504210)) = box36653_4_gram189_run0 := by decide +kernel

private def box36653_4_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram189_run0.bind (run row36653Orientation.signs 8 0x6153614365823162615231428241653142314321538043805310321053a84286a384618440516431))).map Grid.toRows)
private def box36653_4_gram189_run8 : Option (Grid 11) := box36653_4_gram189_run8Rows.map Grid.ofRows
private theorem box36653_4_gram189_run8_eq : (box36653_4_gram189_run0.bind (run row36653Orientation.signs 8 0x6153614365823162615231428241653142314321538043805310321053a84286a384618440516431)) = box36653_4_gram189_run8 := by decide +kernel

private def box36653_4_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram189_run8.bind (run row36653Orientation.signs 8 0x615361436582316261523142824165314231432153804380))).map Grid.toRows)
private def box36653_4_gram189_run16 : Option (Grid 11) := box36653_4_gram189_run16Rows.map Grid.ofRows
private theorem box36653_4_gram189_run16_eq : (box36653_4_gram189_run8.bind (run row36653Orientation.signs 8 0x615361436582316261523142824165314231432153804380)) = box36653_4_gram189_run16 := by decide +kernel

private def box36653_4_gram189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram189_run16.bind (run row36653Orientation.signs 4 0x6153614365823162))).map Grid.toRows)
private def box36653_4_gram189_run24 : Option (Grid 11) := box36653_4_gram189_run24Rows.map Grid.ofRows
private theorem box36653_4_gram189_run24_eq : (box36653_4_gram189_run16.bind (run row36653Orientation.signs 4 0x6153614365823162)) = box36653_4_gram189_run24 := by decide +kernel

private theorem box36653_4_gram189_run : box36653_4_gram187_right.bind (run row36653Orientation.signs 28 0x6153614365823162615231428241653142314321538043805310321053a84286a38461844051643154315480538043803180825081504210) = box36653_4_gram189_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x6153614365823162615231428241653142314321538043805310321053a84286a38461844051643154315480538043803180825081504210 box36653_4_gram189_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x6153614365823162615231428241653142314321538043805310321053a84286a384618440516431 box36653_4_gram189_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x615361436582316261523142824165314231432153804380 box36653_4_gram189_run16_eq (box36653_4_gram189_run24_eq)))

def box36653_4_gram189 : Tree 11 := .close 28 0x6153614365823162615231428241653142314321538043805310321053a84286a38461844051643154315480538043803180825081504210
private theorem box36653_4_gram189_checked : box36653_4_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram187_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram189_run (by decide +kernel)

def box36653_4_gram187 : Tree 11 := .split 17 0x61846483438061204051548032606032405154804051548053103210318081502150 0 8 (81023708771912) box36653_4_gram188 box36653_4_gram189
private theorem box36653_4_gram187_checked : box36653_4_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram186_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram187_run box36653_4_gram187_left_eq box36653_4_gram187_right_eq box36653_4_gram188_checked box36653_4_gram189_checked

private def box36653_4_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram186_right.bind (run row36653Orientation.signs 8 0x61206032405154805320321040515480318081502150))).map Grid.toRows)
private def box36653_4_gram190_run0 : Option (Grid 11) := box36653_4_gram190_run0Rows.map Grid.ofRows
private theorem box36653_4_gram190_run0_eq : (box36653_4_gram186_right.bind (run row36653Orientation.signs 8 0x61206032405154805320321040515480318081502150)) = box36653_4_gram190_run0 := by decide +kernel

private def box36653_4_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram190_run0.bind (run row36653Orientation.signs 3 0x612060324051))).map Grid.toRows)
private def box36653_4_gram190_run8 : Option (Grid 11) := box36653_4_gram190_run8Rows.map Grid.ofRows
private theorem box36653_4_gram190_run8_eq : (box36653_4_gram190_run0.bind (run row36653Orientation.signs 3 0x612060324051)) = box36653_4_gram190_run8 := by decide +kernel

private theorem box36653_4_gram190_run : box36653_4_gram186_right.bind (run row36653Orientation.signs 11 0x61206032405154805320321040515480318081502150) = box36653_4_gram190_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x61206032405154805320321040515480318081502150 box36653_4_gram190_run0_eq (box36653_4_gram190_run8_eq)

private def box36653_4_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram190_run8 0 0 0 8 (81023708771912) false).map Grid.toRows)
private def box36653_4_gram190_left : Option (Grid 11) := box36653_4_gram190_leftRows.map Grid.ofRows
private theorem box36653_4_gram190_left_eq : splitChild? row36653Orientation.signs box36653_4_gram190_run8 0 0 0 8 (81023708771912) false = box36653_4_gram190_left := by decide +kernel

private def box36653_4_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram190_run8 0 0 0 8 (81023708771912) true).map Grid.toRows)
private def box36653_4_gram190_right : Option (Grid 11) := box36653_4_gram190_rightRows.map Grid.ofRows
private theorem box36653_4_gram190_right_eq : splitChild? row36653Orientation.signs box36653_4_gram190_run8 0 0 0 8 (81023708771912) true = box36653_4_gram190_right := by decide +kernel

private def box36653_4_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram190_left.bind (run row36653Orientation.signs 8 0x10838162316261323261326061206184603232616431618464834380318082508150))).map Grid.toRows)
private def box36653_4_gram191_run0 : Option (Grid 11) := box36653_4_gram191_run0Rows.map Grid.ofRows
private theorem box36653_4_gram191_run0_eq : (box36653_4_gram190_left.bind (run row36653Orientation.signs 8 0x10838162316261323261326061206184603232616431618464834380318082508150)) = box36653_4_gram191_run0 := by decide +kernel

private def box36653_4_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram191_run0.bind (run row36653Orientation.signs 8 0x108381623162613232613260612061846032))).map Grid.toRows)
private def box36653_4_gram191_run8 : Option (Grid 11) := box36653_4_gram191_run8Rows.map Grid.ofRows
private theorem box36653_4_gram191_run8_eq : (box36653_4_gram191_run0.bind (run row36653Orientation.signs 8 0x108381623162613232613260612061846032)) = box36653_4_gram191_run8 := by decide +kernel

private def box36653_4_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram191_run8.bind (run row36653Orientation.signs 1 0x1083))).map Grid.toRows)
private def box36653_4_gram191_run16 : Option (Grid 11) := box36653_4_gram191_run16Rows.map Grid.ofRows
private theorem box36653_4_gram191_run16_eq : (box36653_4_gram191_run8.bind (run row36653Orientation.signs 1 0x1083)) = box36653_4_gram191_run16 := by decide +kernel

private theorem box36653_4_gram191_run : box36653_4_gram190_left.bind (run row36653Orientation.signs 17 0x10838162316261323261326061206184603232616431618464834380318082508150) = box36653_4_gram191_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x10838162316261323261326061206184603232616431618464834380318082508150 box36653_4_gram191_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x108381623162613232613260612061846032 box36653_4_gram191_run8_eq (box36653_4_gram191_run16_eq))

def box36653_4_gram191 : Tree 11 := .close 17 0x10838162316261323261326061206184603232616431618464834380318082508150
private theorem box36653_4_gram191_checked : box36653_4_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram190_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram191_run (by decide +kernel)

private def box36653_4_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram190_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240516531543143805320321053a86184a3546453405154315380438031808150))).map Grid.toRows)
private def box36653_4_gram192_run0 : Option (Grid 11) := box36653_4_gram192_run0Rows.map Grid.ofRows
private theorem box36653_4_gram192_run0_eq : (box36653_4_gram190_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240516531543143805320321053a86184a3546453405154315380438031808150)) = box36653_4_gram192_run0 := by decide +kernel

private def box36653_4_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram192_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240516531543143805320321053a86184))).map Grid.toRows)
private def box36653_4_gram192_run8 : Option (Grid 11) := box36653_4_gram192_run8Rows.map Grid.ofRows
private theorem box36653_4_gram192_run8_eq : (box36653_4_gram192_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240516531543143805320321053a86184)) = box36653_4_gram192_run8 := by decide +kernel

private def box36653_4_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram192_run8.bind (run row36653Orientation.signs 5 0x40866084406364536052))).map Grid.toRows)
private def box36653_4_gram192_run16 : Option (Grid 11) := box36653_4_gram192_run16Rows.map Grid.ofRows
private theorem box36653_4_gram192_run16_eq : (box36653_4_gram192_run8.bind (run row36653Orientation.signs 5 0x40866084406364536052)) = box36653_4_gram192_run16 := by decide +kernel

private theorem box36653_4_gram192_run : box36653_4_gram190_right.bind (run row36653Orientation.signs 21 0x4086608440636453605240516531543143805320321053a86184a3546453405154315380438031808150) = box36653_4_gram192_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x4086608440636453605240516531543143805320321053a86184a3546453405154315380438031808150 box36653_4_gram192_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x4086608440636453605240516531543143805320321053a86184 box36653_4_gram192_run8_eq (box36653_4_gram192_run16_eq))

def box36653_4_gram192 : Tree 11 := .close 21 0x4086608440636453605240516531543143805320321053a86184a3546453405154315380438031808150
private theorem box36653_4_gram192_checked : box36653_4_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram190_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram192_run (by decide +kernel)

def box36653_4_gram190 : Tree 11 := .split 11 0x61206032405154805320321040515480318081502150 0 8 (81023708771912) box36653_4_gram191 box36653_4_gram192
private theorem box36653_4_gram190_checked : box36653_4_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram186_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram190_run box36653_4_gram190_left_eq box36653_4_gram190_right_eq box36653_4_gram191_checked box36653_4_gram192_checked

def box36653_4_gram186 : Tree 11 := .split 0 0x0 0 5 (183551131428281) box36653_4_gram187 box36653_4_gram190
private theorem box36653_4_gram186_checked : box36653_4_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram184_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram186_run box36653_4_gram186_left_eq box36653_4_gram186_right_eq box36653_4_gram187_checked box36653_4_gram190_checked

def box36653_4_gram184 : Tree 11 := .split 1 0x4051 5 8 (-119471492268052) box36653_4_gram185 box36653_4_gram186
private theorem box36653_4_gram184_checked : box36653_4_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram174_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram184_run box36653_4_gram184_left_eq box36653_4_gram184_right_eq box36653_4_gram185_checked box36653_4_gram186_checked

def box36653_4_gram174 : Tree 11 := .split 0 0x0 0 8 (68207780939866) box36653_4_gram175 box36653_4_gram184
private theorem box36653_4_gram174_checked : box36653_4_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram162_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram174_run box36653_4_gram174_left_eq box36653_4_gram174_right_eq box36653_4_gram175_checked box36653_4_gram184_checked

def box36653_4_gram162 : Tree 11 := .split 0 0x0 0 5 (170735203596235) box36653_4_gram163 box36653_4_gram174
private theorem box36653_4_gram162_checked : box36653_4_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram158_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram162_run box36653_4_gram162_left_eq box36653_4_gram162_right_eq box36653_4_gram163_checked box36653_4_gram174_checked

def box36653_4_gram158 : Tree 11 := .split 1 0xa083 5 8 (-145103347932144) box36653_4_gram159 box36653_4_gram162
private theorem box36653_4_gram158_checked : box36653_4_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram146_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram158_run box36653_4_gram158_left_eq box36653_4_gram158_right_eq box36653_4_gram159_checked box36653_4_gram162_checked

def box36653_4_gram146 : Tree 11 := .split 0 0x0 0 8 (42575925275774) box36653_4_gram147 box36653_4_gram158
theorem box36653_4_gram146_checked : box36653_4_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram120_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram146_run box36653_4_gram146_left_eq box36653_4_gram146_right_eq box36653_4_gram147_checked box36653_4_gram158_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
