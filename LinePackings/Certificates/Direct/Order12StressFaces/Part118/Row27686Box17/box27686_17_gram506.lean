module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram500_right.bind (run row27686Orientation.signs 11 0x2130321043a7217375a132102173a371213032102173))).map Grid.toRows)
private def box27686_17_gram506_run0 : Option (Grid 12) := box27686_17_gram506_run0Rows.map Grid.ofRows
private theorem box27686_17_gram506_run0_eq : (box27686_17_gram500_right.bind (run row27686Orientation.signs 11 0x2130321043a7217375a132102173a371213032102173)) = box27686_17_gram506_run0 := by decide +kernel

private theorem box27686_17_gram506_run : box27686_17_gram500_right.bind (run row27686Orientation.signs 11 0x2130321043a7217375a132102173a371213032102173) = box27686_17_gram506_run0 :=
  box27686_17_gram506_run0_eq

private def box27686_17_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram506_run0 0 0 1 7 (-49607757216367) false).map Grid.toRows)
private def box27686_17_gram506_left : Option (Grid 12) := box27686_17_gram506_leftRows.map Grid.ofRows
private theorem box27686_17_gram506_left_eq : splitChild? row27686Orientation.signs box27686_17_gram506_run0 0 0 1 7 (-49607757216367) false = box27686_17_gram506_left := by decide +kernel

private def box27686_17_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram506_run0 0 0 1 7 (-49607757216367) true).map Grid.toRows)
private def box27686_17_gram506_right : Option (Grid 12) := box27686_17_gram506_rightRows.map Grid.ofRows
private theorem box27686_17_gram506_right_eq : splitChild? row27686Orientation.signs box27686_17_gram506_run0 0 0 1 7 (-49607757216367) true = box27686_17_gram506_right := by decide +kernel

private def box27686_17_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram506_left.bind (run row27686Orientation.signs 9 0xa9536152537195415273637275a154719230))).map Grid.toRows)
private def box27686_17_gram507_run0 : Option (Grid 12) := box27686_17_gram507_run0Rows.map Grid.ofRows
private theorem box27686_17_gram507_run0_eq : (box27686_17_gram506_left.bind (run row27686Orientation.signs 9 0xa9536152537195415273637275a154719230)) = box27686_17_gram507_run0 := by decide +kernel

private theorem box27686_17_gram507_run : box27686_17_gram506_left.bind (run row27686Orientation.signs 9 0xa9536152537195415273637275a154719230) = box27686_17_gram507_run0 :=
  box27686_17_gram507_run0_eq

private def box27686_17_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram507_run0 0 0 1 10 (130542821073619) false).map Grid.toRows)
private def box27686_17_gram507_left : Option (Grid 12) := box27686_17_gram507_leftRows.map Grid.ofRows
private theorem box27686_17_gram507_left_eq : splitChild? row27686Orientation.signs box27686_17_gram507_run0 0 0 1 10 (130542821073619) false = box27686_17_gram507_left := by decide +kernel

private def box27686_17_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram507_run0 0 0 1 10 (130542821073619) true).map Grid.toRows)
private def box27686_17_gram507_right : Option (Grid 12) := box27686_17_gram507_rightRows.map Grid.ofRows
private theorem box27686_17_gram507_right_eq : splitChild? row27686Orientation.signs box27686_17_gram507_run0 0 0 1 10 (130542821073619) true = box27686_17_gram507_right := by decide +kernel

private def box27686_17_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram507_left.bind (run row27686Orientation.signs 3 0x765387a175a1))).map Grid.toRows)
private def box27686_17_gram508_run0 : Option (Grid 12) := box27686_17_gram508_run0Rows.map Grid.ofRows
private theorem box27686_17_gram508_run0_eq : (box27686_17_gram507_left.bind (run row27686Orientation.signs 3 0x765387a175a1)) = box27686_17_gram508_run0 := by decide +kernel

private theorem box27686_17_gram508_run : box27686_17_gram507_left.bind (run row27686Orientation.signs 3 0x765387a175a1) = box27686_17_gram508_run0 :=
  box27686_17_gram508_run0_eq

private def box27686_17_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram508_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram508_left : Option (Grid 12) := box27686_17_gram508_leftRows.map Grid.ofRows
private theorem box27686_17_gram508_left_eq : splitChild? row27686Orientation.signs box27686_17_gram508_run0 0 0 3 7 (4418503317507) false = box27686_17_gram508_left := by decide +kernel

private def box27686_17_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram508_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram508_right : Option (Grid 12) := box27686_17_gram508_rightRows.map Grid.ofRows
private theorem box27686_17_gram508_right_eq : splitChild? row27686Orientation.signs box27686_17_gram508_run0 0 0 3 7 (4418503317507) true = box27686_17_gram508_right := by decide +kernel

private def box27686_17_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram508_left.bind (run row27686Orientation.signs 32 0x61a5a273a6212130321061a5a27321732130321021737032a621213032102130321061a521732130321021734031a6212130321075a3a2732173a37153714371))).map Grid.toRows)
private def box27686_17_gram509_run0 : Option (Grid 12) := box27686_17_gram509_run0Rows.map Grid.ofRows
private theorem box27686_17_gram509_run0_eq : (box27686_17_gram508_left.bind (run row27686Orientation.signs 32 0x61a5a273a6212130321061a5a27321732130321021737032a621213032102130321061a521732130321021734031a6212130321075a3a2732173a37153714371)) = box27686_17_gram509_run0 := by decide +kernel

private theorem box27686_17_gram509_run : box27686_17_gram508_left.bind (run row27686Orientation.signs 32 0x61a5a273a6212130321061a5a27321732130321021737032a621213032102130321061a521732130321021734031a6212130321075a3a2732173a37153714371) = box27686_17_gram509_run0 :=
  box27686_17_gram509_run0_eq

private def box27686_17_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram509_run0 0 0 1 7 (-59233221216181) false).map Grid.toRows)
private def box27686_17_gram509_left : Option (Grid 12) := box27686_17_gram509_leftRows.map Grid.ofRows
private theorem box27686_17_gram509_left_eq : splitChild? row27686Orientation.signs box27686_17_gram509_run0 0 0 1 7 (-59233221216181) false = box27686_17_gram509_left := by decide +kernel

private def box27686_17_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram509_run0 0 0 1 7 (-59233221216181) true).map Grid.toRows)
private def box27686_17_gram509_right : Option (Grid 12) := box27686_17_gram509_rightRows.map Grid.ofRows
private theorem box27686_17_gram509_right_eq : splitChild? row27686Orientation.signs box27686_17_gram509_run0 0 0 1 7 (-59233221216181) true = box27686_17_gram509_right := by decide +kernel

private def box27686_17_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram509_left.bind (run row27686Orientation.signs 32 0x918798b696a586a59574917497a387a395a385a375a3a693a98385738173a3828732537182619731a6216321a940984086b998b686a561a575a390a38493a98385738273817380739853954385718471547153714031a621a940961084a761a587a375a3a2732173a0739143607275a1a471a371537143717031a621762160213210))).map Grid.toRows)
private def box27686_17_gram510_run0 : Option (Grid 12) := box27686_17_gram510_run0Rows.map Grid.ofRows
private theorem box27686_17_gram510_run0_eq : (box27686_17_gram509_left.bind (run row27686Orientation.signs 32 0x918798b696a586a59574917497a387a395a385a375a3a693a98385738173a3828732537182619731a6216321a940984086b998b686a561a575a390a38493a98385738273817380739853954385718471547153714031a621a940961084a761a587a375a3a2732173a0739143607275a1a471a371537143717031a621762160213210)) = box27686_17_gram510_run0 := by decide +kernel

private def box27686_17_gram510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram510_run0.bind (run row27686Orientation.signs 32 0x918798b696a586a59574917497a387a395a385a375a3a693a98385738173a3828732537182619731a6216321a940984086b998b686a561a575a390a38493a9838573))).map Grid.toRows)
private def box27686_17_gram510_run32 : Option (Grid 12) := box27686_17_gram510_run32Rows.map Grid.ofRows
private theorem box27686_17_gram510_run32_eq : (box27686_17_gram510_run0.bind (run row27686Orientation.signs 32 0x918798b696a586a59574917497a387a395a385a375a3a693a98385738173a3828732537182619731a6216321a940984086b998b686a561a575a390a38493a9838573)) = box27686_17_gram510_run32 := by decide +kernel

private def box27686_17_gram510_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram510_run32.bind (run row27686Orientation.signs 1 0x9187))).map Grid.toRows)
private def box27686_17_gram510_run64 : Option (Grid 12) := box27686_17_gram510_run64Rows.map Grid.ofRows
private theorem box27686_17_gram510_run64_eq : (box27686_17_gram510_run32.bind (run row27686Orientation.signs 1 0x9187)) = box27686_17_gram510_run64 := by decide +kernel

private theorem box27686_17_gram510_run : box27686_17_gram509_left.bind (run row27686Orientation.signs 65 0x918798b696a586a59574917497a387a395a385a375a3a693a98385738173a3828732537182619731a6216321a940984086b998b686a561a575a390a38493a98385738273817380739853954385718471547153714031a621a940961084a761a587a375a3a2732173a0739143607275a1a471a371537143717031a621762160213210) = box27686_17_gram510_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x918798b696a586a59574917497a387a395a385a375a3a693a98385738173a3828732537182619731a6216321a940984086b998b686a561a575a390a38493a98385738273817380739853954385718471547153714031a621a940961084a761a587a375a3a2732173a0739143607275a1a471a371537143717031a621762160213210 box27686_17_gram510_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x918798b696a586a59574917497a387a395a385a375a3a693a98385738173a3828732537182619731a6216321a940984086b998b686a561a575a390a38493a9838573 box27686_17_gram510_run32_eq (box27686_17_gram510_run64_eq))

def box27686_17_gram510 : Tree 12 := .close 65 0x918798b696a586a59574917497a387a395a385a375a3a693a98385738173a3828732537182619731a6216321a940984086b998b686a561a575a390a38493a98385738273817380739853954385718471547153714031a621a940961084a761a587a375a3a2732173a0739143607275a1a471a371537143717031a621762160213210
private theorem box27686_17_gram510_checked : box27686_17_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram509_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram510_run (by decide +kernel)

private def box27686_17_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram509_right.bind (run row27686Orientation.signs 32 0x32656394649364715371762163212130321061a5639475a3649321736471a62176216321213096103210a273527321739143607275a164a1a4716471a37153714371a62176216021))).map Grid.toRows)
private def box27686_17_gram511_run0 : Option (Grid 12) := box27686_17_gram511_run0Rows.map Grid.ofRows
private theorem box27686_17_gram511_run0_eq : (box27686_17_gram509_right.bind (run row27686Orientation.signs 32 0x32656394649364715371762163212130321061a5639475a3649321736471a62176216321213096103210a273527321739143607275a164a1a4716471a37153714371a62176216021)) = box27686_17_gram511_run0 := by decide +kernel

private def box27686_17_gram511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram511_run0.bind (run row27686Orientation.signs 4 0x3265639464936471))).map Grid.toRows)
private def box27686_17_gram511_run32 : Option (Grid 12) := box27686_17_gram511_run32Rows.map Grid.ofRows
private theorem box27686_17_gram511_run32_eq : (box27686_17_gram511_run0.bind (run row27686Orientation.signs 4 0x3265639464936471)) = box27686_17_gram511_run32 := by decide +kernel

private theorem box27686_17_gram511_run : box27686_17_gram509_right.bind (run row27686Orientation.signs 36 0x32656394649364715371762163212130321061a5639475a3649321736471a62176216321213096103210a273527321739143607275a164a1a4716471a37153714371a62176216021) = box27686_17_gram511_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x32656394649364715371762163212130321061a5639475a3649321736471a62176216321213096103210a273527321739143607275a164a1a4716471a37153714371a62176216021 box27686_17_gram511_run0_eq (box27686_17_gram511_run32_eq)

def box27686_17_gram511 : Tree 12 := .close 36 0x32656394649364715371762163212130321061a5639475a3649321736471a62176216321213096103210a273527321739143607275a164a1a4716471a37153714371a62176216021
private theorem box27686_17_gram511_checked : box27686_17_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram509_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram511_run (by decide +kernel)

def box27686_17_gram509 : Tree 12 := .split 32 0x61a5a273a6212130321061a5a27321732130321021737032a621213032102130321061a521732130321021734031a6212130321075a3a2732173a37153714371 1 7 (-59233221216181) box27686_17_gram510 box27686_17_gram511
private theorem box27686_17_gram509_checked : box27686_17_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram508_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram509_run box27686_17_gram509_left_eq box27686_17_gram509_right_eq box27686_17_gram510_checked box27686_17_gram511_checked

private def box27686_17_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram508_right.bind (run row27686Orientation.signs 30 0x61a5a6212130321061a52173a6212130321061a5a2732173a62191402130321061a58573703253714031a6212130321087a375a3a2732173a3714371))).map Grid.toRows)
private def box27686_17_gram512_run0 : Option (Grid 12) := box27686_17_gram512_run0Rows.map Grid.ofRows
private theorem box27686_17_gram512_run0_eq : (box27686_17_gram508_right.bind (run row27686Orientation.signs 30 0x61a5a6212130321061a52173a6212130321061a5a2732173a62191402130321061a58573703253714031a6212130321087a375a3a2732173a3714371)) = box27686_17_gram512_run0 := by decide +kernel

private theorem box27686_17_gram512_run : box27686_17_gram508_right.bind (run row27686Orientation.signs 30 0x61a5a6212130321061a52173a6212130321061a5a2732173a62191402130321061a58573703253714031a6212130321087a375a3a2732173a3714371) = box27686_17_gram512_run0 :=
  box27686_17_gram512_run0_eq

private def box27686_17_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram512_run0 0 0 1 7 (-59233221216181) false).map Grid.toRows)
private def box27686_17_gram512_left : Option (Grid 12) := box27686_17_gram512_leftRows.map Grid.ofRows
private theorem box27686_17_gram512_left_eq : splitChild? row27686Orientation.signs box27686_17_gram512_run0 0 0 1 7 (-59233221216181) false = box27686_17_gram512_left := by decide +kernel

private def box27686_17_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram512_run0 0 0 1 7 (-59233221216181) true).map Grid.toRows)
private def box27686_17_gram512_right : Option (Grid 12) := box27686_17_gram512_rightRows.map Grid.ofRows
private theorem box27686_17_gram512_right_eq : splitChild? row27686Orientation.signs box27686_17_gram512_run0 0 0 1 7 (-59233221216181) true = box27686_17_gram512_right := by decide +kernel

private def box27686_17_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram512_left.bind (run row27686Orientation.signs 32 0xa094a983a073a3828261984086b996b898b686a561a585738273817380739671857184715371974197314031a621984084a787a375a380a38493a273a073807398539543914375a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_17_gram513_run0 : Option (Grid 12) := box27686_17_gram513_run0Rows.map Grid.ofRows
private theorem box27686_17_gram513_run0_eq : (box27686_17_gram512_left.bind (run row27686Orientation.signs 32 0xa094a983a073a3828261984086b996b898b686a561a585738273817380739671857184715371974197314031a621984084a787a375a380a38493a273a073807398539543914375a1a4715471a3715371437170317621)) = box27686_17_gram513_run0 := by decide +kernel

private def box27686_17_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram513_run0.bind (run row27686Orientation.signs 11 0xa094a983a073a3828261984086b996b898b686a561a5))).map Grid.toRows)
private def box27686_17_gram513_run32 : Option (Grid 12) := box27686_17_gram513_run32Rows.map Grid.ofRows
private theorem box27686_17_gram513_run32_eq : (box27686_17_gram513_run0.bind (run row27686Orientation.signs 11 0xa094a983a073a3828261984086b996b898b686a561a5)) = box27686_17_gram513_run32 := by decide +kernel

private theorem box27686_17_gram513_run : box27686_17_gram512_left.bind (run row27686Orientation.signs 43 0xa094a983a073a3828261984086b996b898b686a561a585738273817380739671857184715371974197314031a621984084a787a375a380a38493a273a073807398539543914375a1a4715471a3715371437170317621) = box27686_17_gram513_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa094a983a073a3828261984086b996b898b686a561a585738273817380739671857184715371974197314031a621984084a787a375a380a38493a273a073807398539543914375a1a4715471a3715371437170317621 box27686_17_gram513_run0_eq (box27686_17_gram513_run32_eq)

def box27686_17_gram513 : Tree 12 := .close 43 0xa094a983a073a3828261984086b996b898b686a561a585738273817380739671857184715371974197314031a621984084a787a375a380a38493a273a073807398539543914375a1a4715471a3715371437170317621
private theorem box27686_17_gram513_checked : box27686_17_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram512_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram513_run (by decide +kernel)

private def box27686_17_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram512_right.bind (run row27686Orientation.signs 32 0x8197918798b696a586a5a6859574917497a387a395a385a375a3a983a382873281328261a621a94098402130321086b996b898b686a561a582a384938573a27382738173217380739671857154715371974197314031a621762198402130321084a7617587a375a380a38493a2732173a0738073985395439143763287a175a1a4715471a37163715371437170317621))).map Grid.toRows)
private def box27686_17_gram514_run0 : Option (Grid 12) := box27686_17_gram514_run0Rows.map Grid.ofRows
private theorem box27686_17_gram514_run0_eq : (box27686_17_gram512_right.bind (run row27686Orientation.signs 32 0x8197918798b696a586a5a6859574917497a387a395a385a375a3a983a382873281328261a621a94098402130321086b996b898b686a561a582a384938573a27382738173217380739671857154715371974197314031a621762198402130321084a7617587a375a380a38493a2732173a0738073985395439143763287a175a1a4715471a37163715371437170317621)) = box27686_17_gram514_run0 := by decide +kernel

private def box27686_17_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram514_run0.bind (run row27686Orientation.signs 32 0x8197918798b696a586a5a6859574917497a387a395a385a375a3a983a382873281328261a621a94098402130321086b996b898b686a561a582a384938573a27382738173217380739671857154715371))).map Grid.toRows)
private def box27686_17_gram514_run32 : Option (Grid 12) := box27686_17_gram514_run32Rows.map Grid.ofRows
private theorem box27686_17_gram514_run32_eq : (box27686_17_gram514_run0.bind (run row27686Orientation.signs 32 0x8197918798b696a586a5a6859574917497a387a395a385a375a3a983a382873281328261a621a94098402130321086b996b898b686a561a582a384938573a27382738173217380739671857154715371)) = box27686_17_gram514_run32 := by decide +kernel

private def box27686_17_gram514_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram514_run32.bind (run row27686Orientation.signs 8 0x8197918798b696a586a5a68595749174))).map Grid.toRows)
private def box27686_17_gram514_run64 : Option (Grid 12) := box27686_17_gram514_run64Rows.map Grid.ofRows
private theorem box27686_17_gram514_run64_eq : (box27686_17_gram514_run32.bind (run row27686Orientation.signs 8 0x8197918798b696a586a5a68595749174)) = box27686_17_gram514_run64 := by decide +kernel

private theorem box27686_17_gram514_run : box27686_17_gram512_right.bind (run row27686Orientation.signs 72 0x8197918798b696a586a5a6859574917497a387a395a385a375a3a983a382873281328261a621a94098402130321086b996b898b686a561a582a384938573a27382738173217380739671857154715371974197314031a621762198402130321084a7617587a375a380a38493a2732173a0738073985395439143763287a175a1a4715471a37163715371437170317621) = box27686_17_gram514_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x8197918798b696a586a5a6859574917497a387a395a385a375a3a983a382873281328261a621a94098402130321086b996b898b686a561a582a384938573a27382738173217380739671857154715371974197314031a621762198402130321084a7617587a375a380a38493a2732173a0738073985395439143763287a175a1a4715471a37163715371437170317621 box27686_17_gram514_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x8197918798b696a586a5a6859574917497a387a395a385a375a3a983a382873281328261a621a94098402130321086b996b898b686a561a582a384938573a27382738173217380739671857154715371 box27686_17_gram514_run32_eq (box27686_17_gram514_run64_eq))

def box27686_17_gram514 : Tree 12 := .close 72 0x8197918798b696a586a5a6859574917497a387a395a385a375a3a983a382873281328261a621a94098402130321086b996b898b686a561a582a384938573a27382738173217380739671857154715371974197314031a621762198402130321084a7617587a375a380a38493a2732173a0738073985395439143763287a175a1a4715471a37163715371437170317621
private theorem box27686_17_gram514_checked : box27686_17_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram512_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram514_run (by decide +kernel)

def box27686_17_gram512 : Tree 12 := .split 30 0x61a5a6212130321061a52173a6212130321061a5a2732173a62191402130321061a58573703253714031a6212130321087a375a3a2732173a3714371 1 7 (-59233221216181) box27686_17_gram513 box27686_17_gram514
private theorem box27686_17_gram512_checked : box27686_17_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram508_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram512_run box27686_17_gram512_left_eq box27686_17_gram512_right_eq box27686_17_gram513_checked box27686_17_gram514_checked

def box27686_17_gram508 : Tree 12 := .split 3 0x765387a175a1 3 7 (4418503317507) box27686_17_gram509 box27686_17_gram512
private theorem box27686_17_gram508_checked : box27686_17_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram507_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram508_run box27686_17_gram508_left_eq box27686_17_gram508_right_eq box27686_17_gram509_checked box27686_17_gram512_checked

private def box27686_17_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram507_right.bind (run row27686Orientation.signs 7 0x645176a2a27387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram515_run0 : Option (Grid 12) := box27686_17_gram515_run0Rows.map Grid.ofRows
private theorem box27686_17_gram515_run0_eq : (box27686_17_gram507_right.bind (run row27686Orientation.signs 7 0x645176a2a27387a175a1a471a371)) = box27686_17_gram515_run0 := by decide +kernel

private theorem box27686_17_gram515_run : box27686_17_gram507_right.bind (run row27686Orientation.signs 7 0x645176a2a27387a175a1a471a371) = box27686_17_gram515_run0 :=
  box27686_17_gram515_run0_eq

private def box27686_17_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram515_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram515_left : Option (Grid 12) := box27686_17_gram515_leftRows.map Grid.ofRows
private theorem box27686_17_gram515_left_eq : splitChild? row27686Orientation.signs box27686_17_gram515_run0 0 0 3 7 (4418503317507) false = box27686_17_gram515_left := by decide +kernel

private def box27686_17_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram515_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram515_right : Option (Grid 12) := box27686_17_gram515_rightRows.map Grid.ofRows
private theorem box27686_17_gram515_right_eq : splitChild? row27686Orientation.signs box27686_17_gram515_run0 0 0 3 7 (4418503317507) true = box27686_17_gram515_right := by decide +kernel

private def box27686_17_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram515_left.bind (run row27686Orientation.signs 32 0x64502130321061a5a2738273217350736072703264a1547142315031a621762160212130321061a5a621a27321732130321061a575a321734031a6212130321087a3a2732173a37153714371))).map Grid.toRows)
private def box27686_17_gram516_run0 : Option (Grid 12) := box27686_17_gram516_run0Rows.map Grid.ofRows
private theorem box27686_17_gram516_run0_eq : (box27686_17_gram515_left.bind (run row27686Orientation.signs 32 0x64502130321061a5a2738273217350736072703264a1547142315031a621762160212130321061a5a621a27321732130321061a575a321734031a6212130321087a3a2732173a37153714371)) = box27686_17_gram516_run0 := by decide +kernel

private def box27686_17_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram516_run0.bind (run row27686Orientation.signs 6 0x64502130321061a5a2738273))).map Grid.toRows)
private def box27686_17_gram516_run32 : Option (Grid 12) := box27686_17_gram516_run32Rows.map Grid.ofRows
private theorem box27686_17_gram516_run32_eq : (box27686_17_gram516_run0.bind (run row27686Orientation.signs 6 0x64502130321061a5a2738273)) = box27686_17_gram516_run32 := by decide +kernel

private theorem box27686_17_gram516_run : box27686_17_gram515_left.bind (run row27686Orientation.signs 38 0x64502130321061a5a2738273217350736072703264a1547142315031a621762160212130321061a5a621a27321732130321061a575a321734031a6212130321087a3a2732173a37153714371) = box27686_17_gram516_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x64502130321061a5a2738273217350736072703264a1547142315031a621762160212130321061a5a621a27321732130321061a575a321734031a6212130321087a3a2732173a37153714371 box27686_17_gram516_run0_eq (box27686_17_gram516_run32_eq)

private def box27686_17_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram516_run32 0 0 1 7 (-59233221216181) false).map Grid.toRows)
private def box27686_17_gram516_left : Option (Grid 12) := box27686_17_gram516_leftRows.map Grid.ofRows
private theorem box27686_17_gram516_left_eq : splitChild? row27686Orientation.signs box27686_17_gram516_run32 0 0 1 7 (-59233221216181) false = box27686_17_gram516_left := by decide +kernel

private def box27686_17_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram516_run32 0 0 1 7 (-59233221216181) true).map Grid.toRows)
private def box27686_17_gram516_right : Option (Grid 12) := box27686_17_gram516_rightRows.map Grid.ofRows
private theorem box27686_17_gram516_right_eq : splitChild? row27686Orientation.signs box27686_17_gram516_run32 0 0 1 7 (-59233221216181) true = box27686_17_gram516_right := by decide +kernel

private def box27686_17_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram516_left.bind (run row27686Orientation.signs 32 0x61b8b19898b661a5917496a3a693b193a9839753a653a3829562b16281325371826186216321a94098409140961086b963b9b39898b6b29661a592a390a3849382735273807398539543847154714031a6216021a940961061a587a375a38573a273a07391436072843275a1a471a371537143717031a6218621762160213210))).map Grid.toRows)
private def box27686_17_gram517_run0 : Option (Grid 12) := box27686_17_gram517_run0Rows.map Grid.ofRows
private theorem box27686_17_gram517_run0_eq : (box27686_17_gram516_left.bind (run row27686Orientation.signs 32 0x61b8b19898b661a5917496a3a693b193a9839753a653a3829562b16281325371826186216321a94098409140961086b963b9b39898b6b29661a592a390a3849382735273807398539543847154714031a6216021a940961061a587a375a38573a273a07391436072843275a1a471a371537143717031a6218621762160213210)) = box27686_17_gram517_run0 := by decide +kernel

private def box27686_17_gram517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram517_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b661a5917496a3a693b193a9839753a653a3829562b16281325371826186216321a94098409140961086b963b9b39898b6b29661a592a390a38493))).map Grid.toRows)
private def box27686_17_gram517_run32 : Option (Grid 12) := box27686_17_gram517_run32Rows.map Grid.ofRows
private theorem box27686_17_gram517_run32_eq : (box27686_17_gram517_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b661a5917496a3a693b193a9839753a653a3829562b16281325371826186216321a94098409140961086b963b9b39898b6b29661a592a390a38493)) = box27686_17_gram517_run32 := by decide +kernel

private theorem box27686_17_gram517_run : box27686_17_gram516_left.bind (run row27686Orientation.signs 64 0x61b8b19898b661a5917496a3a693b193a9839753a653a3829562b16281325371826186216321a94098409140961086b963b9b39898b6b29661a592a390a3849382735273807398539543847154714031a6216021a940961061a587a375a38573a273a07391436072843275a1a471a371537143717031a6218621762160213210) = box27686_17_gram517_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x61b8b19898b661a5917496a3a693b193a9839753a653a3829562b16281325371826186216321a94098409140961086b963b9b39898b6b29661a592a390a3849382735273807398539543847154714031a6216021a940961061a587a375a38573a273a07391436072843275a1a471a371537143717031a6218621762160213210 box27686_17_gram517_run0_eq (box27686_17_gram517_run32_eq)

def box27686_17_gram517 : Tree 12 := .close 64 0x61b8b19898b661a5917496a3a693b193a9839753a653a3829562b16281325371826186216321a94098409140961086b963b9b39898b6b29661a592a390a3849382735273807398539543847154714031a6216021a940961061a587a375a38573a273a07391436072843275a1a471a371537143717031a6218621762160213210
private theorem box27686_17_gram517_checked : box27686_17_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram516_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram517_run (by decide +kernel)

private def box27686_17_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram516_right.bind (run row27686Orientation.signs 18 0x326563946493527364717621213096103210637575a3217391436372a371537143717621))).map Grid.toRows)
private def box27686_17_gram518_run0 : Option (Grid 12) := box27686_17_gram518_run0Rows.map Grid.ofRows
private theorem box27686_17_gram518_run0_eq : (box27686_17_gram516_right.bind (run row27686Orientation.signs 18 0x326563946493527364717621213096103210637575a3217391436372a371537143717621)) = box27686_17_gram518_run0 := by decide +kernel

private theorem box27686_17_gram518_run : box27686_17_gram516_right.bind (run row27686Orientation.signs 18 0x326563946493527364717621213096103210637575a3217391436372a371537143717621) = box27686_17_gram518_run0 :=
  box27686_17_gram518_run0_eq

def box27686_17_gram518 : Tree 12 := .close 18 0x326563946493527364717621213096103210637575a3217391436372a371537143717621
private theorem box27686_17_gram518_checked : box27686_17_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram516_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram518_run (by decide +kernel)

def box27686_17_gram516 : Tree 12 := .split 38 0x64502130321061a5a2738273217350736072703264a1547142315031a621762160212130321061a5a621a27321732130321061a575a321734031a6212130321087a3a2732173a37153714371 1 7 (-59233221216181) box27686_17_gram517 box27686_17_gram518
private theorem box27686_17_gram516_checked : box27686_17_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram515_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram516_run box27686_17_gram516_left_eq box27686_17_gram516_right_eq box27686_17_gram517_checked box27686_17_gram518_checked

private def box27686_17_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram515_right.bind (run row27686Orientation.signs 24 0x2130321061a52173a6212130321061a5a2732173a6212130321061a54031a6212130321043a787a3a2732173a3714371))).map Grid.toRows)
private def box27686_17_gram519_run0 : Option (Grid 12) := box27686_17_gram519_run0Rows.map Grid.ofRows
private theorem box27686_17_gram519_run0_eq : (box27686_17_gram515_right.bind (run row27686Orientation.signs 24 0x2130321061a52173a6212130321061a5a2732173a6212130321061a54031a6212130321043a787a3a2732173a3714371)) = box27686_17_gram519_run0 := by decide +kernel

private theorem box27686_17_gram519_run : box27686_17_gram515_right.bind (run row27686Orientation.signs 24 0x2130321061a52173a6212130321061a5a2732173a6212130321061a54031a6212130321043a787a3a2732173a3714371) = box27686_17_gram519_run0 :=
  box27686_17_gram519_run0_eq

private def box27686_17_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram519_run0 0 0 1 7 (-59233221216181) false).map Grid.toRows)
private def box27686_17_gram519_left : Option (Grid 12) := box27686_17_gram519_leftRows.map Grid.ofRows
private theorem box27686_17_gram519_left_eq : splitChild? row27686Orientation.signs box27686_17_gram519_run0 0 0 1 7 (-59233221216181) false = box27686_17_gram519_left := by decide +kernel

private def box27686_17_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram519_run0 0 0 1 7 (-59233221216181) true).map Grid.toRows)
private def box27686_17_gram519_right : Option (Grid 12) := box27686_17_gram519_rightRows.map Grid.ofRows
private theorem box27686_17_gram519_right_eq : splitChild? row27686Orientation.signs box27686_17_gram519_run0 0 0 1 7 (-59233221216181) true = box27686_17_gram519_right := by decide +kernel

private def box27686_17_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram519_left.bind (run row27686Orientation.signs 32 0x76919671976197417631914063b996b8b39898b690a3a940984086b998b690a3849380739671a0517051504197318621a9409840914061a590a3849382738073507398539543847154714031a621a94084a787a38573a273a073914375a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_17_gram520_run0 : Option (Grid 12) := box27686_17_gram520_run0Rows.map Grid.ofRows
private theorem box27686_17_gram520_run0_eq : (box27686_17_gram519_left.bind (run row27686Orientation.signs 32 0x76919671976197417631914063b996b8b39898b690a3a940984086b998b690a3849380739671a0517051504197318621a9409840914061a590a3849382738073507398539543847154714031a621a94084a787a38573a273a073914375a1a471a3715371437170317621)) = box27686_17_gram520_run0 := by decide +kernel

private def box27686_17_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram520_run0.bind (run row27686Orientation.signs 21 0x76919671976197417631914063b996b8b39898b690a3a940984086b998b690a3849380739671a0517051))).map Grid.toRows)
private def box27686_17_gram520_run32 : Option (Grid 12) := box27686_17_gram520_run32Rows.map Grid.ofRows
private theorem box27686_17_gram520_run32_eq : (box27686_17_gram520_run0.bind (run row27686Orientation.signs 21 0x76919671976197417631914063b996b8b39898b690a3a940984086b998b690a3849380739671a0517051)) = box27686_17_gram520_run32 := by decide +kernel

private theorem box27686_17_gram520_run : box27686_17_gram519_left.bind (run row27686Orientation.signs 53 0x76919671976197417631914063b996b8b39898b690a3a940984086b998b690a3849380739671a0517051504197318621a9409840914061a590a3849382738073507398539543847154714031a621a94084a787a38573a273a073914375a1a471a3715371437170317621) = box27686_17_gram520_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x76919671976197417631914063b996b8b39898b690a3a940984086b998b690a3849380739671a0517051504197318621a9409840914061a590a3849382738073507398539543847154714031a621a94084a787a38573a273a073914375a1a471a3715371437170317621 box27686_17_gram520_run0_eq (box27686_17_gram520_run32_eq)

def box27686_17_gram520 : Tree 12 := .close 53 0x76919671976197417631914063b996b8b39898b690a3a940984086b998b690a3849380739671a0517051504197318621a9409840914061a590a3849382738073507398539543847154714031a621a94084a787a38573a273a073914375a1a471a3715371437170317621
private theorem box27686_17_gram520_checked : box27686_17_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram519_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram520_run (by decide +kernel)

private def box27686_17_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram519_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759853954396715471537197318621762191402130321086b998b661a575a390a385738273217398539543914382a1967154715371974197314031a62186217621a94091402130321043a7617587a375a38573a27382732173a0739143763287a175a1a471a37163715371437170317621))).map Grid.toRows)
private def box27686_17_gram521_run0 : Option (Grid 12) := box27686_17_gram521_run0Rows.map Grid.ofRows
private theorem box27686_17_gram521_run0_eq : (box27686_17_gram519_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759853954396715471537197318621762191402130321086b998b661a575a390a385738273217398539543914382a1967154715371974197314031a62186217621a94091402130321043a7617587a375a38573a27382732173a0739143763287a175a1a471a37163715371437170317621)) = box27686_17_gram521_run0 := by decide +kernel

private def box27686_17_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram521_run0.bind (run row27686Orientation.signs 29 0x63b996b8b39898b663759853954396715471537197318621762191402130321086b998b661a575a390a385738273217398539543914382a19671))).map Grid.toRows)
private def box27686_17_gram521_run32 : Option (Grid 12) := box27686_17_gram521_run32Rows.map Grid.ofRows
private theorem box27686_17_gram521_run32_eq : (box27686_17_gram521_run0.bind (run row27686Orientation.signs 29 0x63b996b8b39898b663759853954396715471537197318621762191402130321086b998b661a575a390a385738273217398539543914382a19671)) = box27686_17_gram521_run32 := by decide +kernel

private theorem box27686_17_gram521_run : box27686_17_gram519_right.bind (run row27686Orientation.signs 61 0x63b996b8b39898b663759853954396715471537197318621762191402130321086b998b661a575a390a385738273217398539543914382a1967154715371974197314031a62186217621a94091402130321043a7617587a375a38573a27382732173a0739143763287a175a1a471a37163715371437170317621) = box27686_17_gram521_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x63b996b8b39898b663759853954396715471537197318621762191402130321086b998b661a575a390a385738273217398539543914382a1967154715371974197314031a62186217621a94091402130321043a7617587a375a38573a27382732173a0739143763287a175a1a471a37163715371437170317621 box27686_17_gram521_run0_eq (box27686_17_gram521_run32_eq)

def box27686_17_gram521 : Tree 12 := .close 61 0x63b996b8b39898b663759853954396715471537197318621762191402130321086b998b661a575a390a385738273217398539543914382a1967154715371974197314031a62186217621a94091402130321043a7617587a375a38573a27382732173a0739143763287a175a1a471a37163715371437170317621
private theorem box27686_17_gram521_checked : box27686_17_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram519_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram521_run (by decide +kernel)

def box27686_17_gram519 : Tree 12 := .split 24 0x2130321061a52173a6212130321061a5a2732173a6212130321061a54031a6212130321043a787a3a2732173a3714371 1 7 (-59233221216181) box27686_17_gram520 box27686_17_gram521
private theorem box27686_17_gram519_checked : box27686_17_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram515_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram519_run box27686_17_gram519_left_eq box27686_17_gram519_right_eq box27686_17_gram520_checked box27686_17_gram521_checked

def box27686_17_gram515 : Tree 12 := .split 7 0x645176a2a27387a175a1a471a371 3 7 (4418503317507) box27686_17_gram516 box27686_17_gram519
private theorem box27686_17_gram515_checked : box27686_17_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram507_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram515_run box27686_17_gram515_left_eq box27686_17_gram515_right_eq box27686_17_gram516_checked box27686_17_gram519_checked

def box27686_17_gram507 : Tree 12 := .split 9 0xa9536152537195415273637275a154719230 1 10 (130542821073619) box27686_17_gram508 box27686_17_gram515
private theorem box27686_17_gram507_checked : box27686_17_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram506_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram507_run box27686_17_gram507_left_eq box27686_17_gram507_right_eq box27686_17_gram508_checked box27686_17_gram515_checked

private def box27686_17_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram506_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698539643954363729671867164715471537143717621642173216321213032106175957487a375a385732173914371325471a37153714371427197314231762173212130321043a7617587a375a32173615276327132a37153717321632121307120321075a3527321737653637287a175a1a37153713271703121303210))).map Grid.toRows)
private def box27686_17_gram522_run0 : Option (Grid 12) := box27686_17_gram522_run0Rows.map Grid.ofRows
private theorem box27686_17_gram522_run0_eq : (box27686_17_gram506_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698539643954363729671867164715471537143717621642173216321213032106175957487a375a385732173914371325471a37153714371427197314231762173212130321043a7617587a375a32173615276327132a37153717321632121307120321075a3527321737653637287a175a1a37153713271703121303210)) = box27686_17_gram522_run0 := by decide +kernel

private def box27686_17_gram522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram522_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698539643954363729671867164715471537143717621642173216321213032106175957487a375a385732173914371325471a37153714371427197314231))).map Grid.toRows)
private def box27686_17_gram522_run32 : Option (Grid 12) := box27686_17_gram522_run32Rows.map Grid.ofRows
private theorem box27686_17_gram522_run32_eq : (box27686_17_gram522_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698539643954363729671867164715471537143717621642173216321213032106175957487a375a385732173914371325471a37153714371427197314231)) = box27686_17_gram522_run32 := by decide +kernel

private def box27686_17_gram522_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram522_run32.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_17_gram522_run64 : Option (Grid 12) := box27686_17_gram522_run64Rows.map Grid.ofRows
private theorem box27686_17_gram522_run64_eq : (box27686_17_gram522_run32.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_17_gram522_run64 := by decide +kernel

private theorem box27686_17_gram522_run : box27686_17_gram506_right.bind (run row27686Orientation.signs 67 0x63b996b8b39898b698539643954363729671867164715471537143717621642173216321213032106175957487a375a385732173914371325471a37153714371427197314231762173212130321043a7617587a375a32173615276327132a37153717321632121307120321075a3527321737653637287a175a1a37153713271703121303210) = box27686_17_gram522_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x63b996b8b39898b698539643954363729671867164715471537143717621642173216321213032106175957487a375a385732173914371325471a37153714371427197314231762173212130321043a7617587a375a32173615276327132a37153717321632121307120321075a3527321737653637287a175a1a37153713271703121303210 box27686_17_gram522_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b698539643954363729671867164715471537143717621642173216321213032106175957487a375a385732173914371325471a37153714371427197314231 box27686_17_gram522_run32_eq (box27686_17_gram522_run64_eq))

def box27686_17_gram522 : Tree 12 := .close 67 0x63b996b8b39898b698539643954363729671867164715471537143717621642173216321213032106175957487a375a385732173914371325471a37153714371427197314231762173212130321043a7617587a375a32173615276327132a37153717321632121307120321075a3527321737653637287a175a1a37153713271703121303210
private theorem box27686_17_gram522_checked : box27686_17_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram506_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram522_run (by decide +kernel)

def box27686_17_gram506 : Tree 12 := .split 11 0x2130321043a7217375a132102173a371213032102173 1 7 (-49607757216367) box27686_17_gram507 box27686_17_gram522
theorem box27686_17_gram506_checked : box27686_17_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram500_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram506_run box27686_17_gram506_left_eq box27686_17_gram506_right_eq box27686_17_gram507_checked box27686_17_gram522_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
