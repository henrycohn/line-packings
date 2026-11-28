module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram2886_run : box27686_28_gram2822_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2822_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2822_right

private def box27686_28_gram2886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2822_right 0 0 3 7 (162097442982182) false).map Grid.toRows)
private def box27686_28_gram2886_left : Option (Grid 12) := box27686_28_gram2886_leftRows.map Grid.ofRows
private theorem box27686_28_gram2886_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2822_right 0 0 3 7 (162097442982182) false = box27686_28_gram2886_left := by decide +kernel

private def box27686_28_gram2886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2822_right 0 0 3 7 (162097442982182) true).map Grid.toRows)
private def box27686_28_gram2886_right : Option (Grid 12) := box27686_28_gram2886_rightRows.map Grid.ofRows
private theorem box27686_28_gram2886_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2822_right 0 0 3 7 (162097442982182) true = box27686_28_gram2886_right := by decide +kernel

private theorem box27686_28_gram2887_run : box27686_28_gram2886_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2886_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2886_left

private def box27686_28_gram2887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2886_left 0 0 1 7 (-75233164462893) false).map Grid.toRows)
private def box27686_28_gram2887_left : Option (Grid 12) := box27686_28_gram2887_leftRows.map Grid.ofRows
private theorem box27686_28_gram2887_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2886_left 0 0 1 7 (-75233164462893) false = box27686_28_gram2887_left := by decide +kernel

private def box27686_28_gram2887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2886_left 0 0 1 7 (-75233164462893) true).map Grid.toRows)
private def box27686_28_gram2887_right : Option (Grid 12) := box27686_28_gram2887_rightRows.map Grid.ofRows
private theorem box27686_28_gram2887_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2886_left 0 0 1 7 (-75233164462893) true = box27686_28_gram2887_right := by decide +kernel

private def box27686_28_gram2888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2887_left.bind (run row27686Orientation.signs 3 0x71a571327531))).map Grid.toRows)
private def box27686_28_gram2888_run0 : Option (Grid 12) := box27686_28_gram2888_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2888_run0_eq : (box27686_28_gram2887_left.bind (run row27686Orientation.signs 3 0x71a571327531)) = box27686_28_gram2888_run0 := by decide +kernel

private theorem box27686_28_gram2888_run : box27686_28_gram2887_left.bind (run row27686Orientation.signs 3 0x71a571327531) = box27686_28_gram2888_run0 :=
  box27686_28_gram2888_run0_eq

def box27686_28_gram2888 : Tree 12 := .close 3 0x71a571327531
private theorem box27686_28_gram2888_checked : box27686_28_gram2888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2887_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2888_run (by decide +kernel)

private theorem box27686_28_gram2889_run : box27686_28_gram2887_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2887_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2887_right

private def box27686_28_gram2889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2887_right 0 0 1 10 (164053118406456) false).map Grid.toRows)
private def box27686_28_gram2889_left : Option (Grid 12) := box27686_28_gram2889_leftRows.map Grid.ofRows
private theorem box27686_28_gram2889_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2887_right 0 0 1 10 (164053118406456) false = box27686_28_gram2889_left := by decide +kernel

private def box27686_28_gram2889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2887_right 0 0 1 10 (164053118406456) true).map Grid.toRows)
private def box27686_28_gram2889_right : Option (Grid 12) := box27686_28_gram2889_rightRows.map Grid.ofRows
private theorem box27686_28_gram2889_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2887_right 0 0 1 10 (164053118406456) true = box27686_28_gram2889_right := by decide +kernel

private theorem box27686_28_gram2890_run : box27686_28_gram2889_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2889_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2889_left

private def box27686_28_gram2890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2889_left 0 0 3 7 (138573812578753) false).map Grid.toRows)
private def box27686_28_gram2890_left : Option (Grid 12) := box27686_28_gram2890_leftRows.map Grid.ofRows
private theorem box27686_28_gram2890_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2889_left 0 0 3 7 (138573812578753) false = box27686_28_gram2890_left := by decide +kernel

private def box27686_28_gram2890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2889_left 0 0 3 7 (138573812578753) true).map Grid.toRows)
private def box27686_28_gram2890_right : Option (Grid 12) := box27686_28_gram2890_rightRows.map Grid.ofRows
private theorem box27686_28_gram2890_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2889_left 0 0 3 7 (138573812578753) true = box27686_28_gram2890_right := by decide +kernel

private theorem box27686_28_gram2891_run : box27686_28_gram2890_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2890_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2890_left

private def box27686_28_gram2891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2890_left 0 0 1 7 (-52005763360802) false).map Grid.toRows)
private def box27686_28_gram2891_left : Option (Grid 12) := box27686_28_gram2891_leftRows.map Grid.ofRows
private theorem box27686_28_gram2891_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2890_left 0 0 1 7 (-52005763360802) false = box27686_28_gram2891_left := by decide +kernel

private def box27686_28_gram2891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2890_left 0 0 1 7 (-52005763360802) true).map Grid.toRows)
private def box27686_28_gram2891_right : Option (Grid 12) := box27686_28_gram2891_rightRows.map Grid.ofRows
private theorem box27686_28_gram2891_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2890_left 0 0 1 7 (-52005763360802) true = box27686_28_gram2891_right := by decide +kernel

private def box27686_28_gram2892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2891_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531))).map Grid.toRows)
private def box27686_28_gram2892_run0 : Option (Grid 12) := box27686_28_gram2892_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2892_run0_eq : (box27686_28_gram2891_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531)) = box27686_28_gram2892_run0 := by decide +kernel

private theorem box27686_28_gram2892_run : box27686_28_gram2891_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531) = box27686_28_gram2892_run0 :=
  box27686_28_gram2892_run0_eq

def box27686_28_gram2892 : Tree 12 := .close 5 0xa751753171a575a17531
private theorem box27686_28_gram2892_checked : box27686_28_gram2892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2891_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2892_run (by decide +kernel)

private def box27686_28_gram2893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2891_right.bind (run row27686Orientation.signs 8 0x321021303210213032a7a273a3714371))).map Grid.toRows)
private def box27686_28_gram2893_run0 : Option (Grid 12) := box27686_28_gram2893_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2893_run0_eq : (box27686_28_gram2891_right.bind (run row27686Orientation.signs 8 0x321021303210213032a7a273a3714371)) = box27686_28_gram2893_run0 := by decide +kernel

private theorem box27686_28_gram2893_run : box27686_28_gram2891_right.bind (run row27686Orientation.signs 8 0x321021303210213032a7a273a3714371) = box27686_28_gram2893_run0 :=
  box27686_28_gram2893_run0_eq

private def box27686_28_gram2893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2893_run0 0 0 1 10 (141507325715165) false).map Grid.toRows)
private def box27686_28_gram2893_left : Option (Grid 12) := box27686_28_gram2893_leftRows.map Grid.ofRows
private theorem box27686_28_gram2893_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2893_run0 0 0 1 10 (141507325715165) false = box27686_28_gram2893_left := by decide +kernel

private def box27686_28_gram2893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2893_run0 0 0 1 10 (141507325715165) true).map Grid.toRows)
private def box27686_28_gram2893_right : Option (Grid 12) := box27686_28_gram2893_rightRows.map Grid.ofRows
private theorem box27686_28_gram2893_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2893_run0 0 0 1 10 (141507325715165) true = box27686_28_gram2893_right := by decide +kernel

private def box27686_28_gram2894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2893_left.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box27686_28_gram2894_run0 : Option (Grid 12) := box27686_28_gram2894_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2894_run0_eq : (box27686_28_gram2893_left.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_28_gram2894_run0 := by decide +kernel

private theorem box27686_28_gram2894_run : box27686_28_gram2893_left.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_28_gram2894_run0 :=
  box27686_28_gram2894_run0_eq

private def box27686_28_gram2894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2894_run0 0 0 3 7 (126811997377039) false).map Grid.toRows)
private def box27686_28_gram2894_left : Option (Grid 12) := box27686_28_gram2894_leftRows.map Grid.ofRows
private theorem box27686_28_gram2894_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2894_run0 0 0 3 7 (126811997377039) false = box27686_28_gram2894_left := by decide +kernel

private def box27686_28_gram2894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2894_run0 0 0 3 7 (126811997377039) true).map Grid.toRows)
private def box27686_28_gram2894_right : Option (Grid 12) := box27686_28_gram2894_rightRows.map Grid.ofRows
private theorem box27686_28_gram2894_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2894_run0 0 0 3 7 (126811997377039) true = box27686_28_gram2894_right := by decide +kernel

private def box27686_28_gram2895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2894_left.bind (run row27686Orientation.signs 5 0x21303210213032a7a371))).map Grid.toRows)
private def box27686_28_gram2895_run0 : Option (Grid 12) := box27686_28_gram2895_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2895_run0_eq : (box27686_28_gram2894_left.bind (run row27686Orientation.signs 5 0x21303210213032a7a371)) = box27686_28_gram2895_run0 := by decide +kernel

private theorem box27686_28_gram2895_run : box27686_28_gram2894_left.bind (run row27686Orientation.signs 5 0x21303210213032a7a371) = box27686_28_gram2895_run0 :=
  box27686_28_gram2895_run0_eq

private def box27686_28_gram2895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2895_run0 0 0 1 7 (-40392062809756) false).map Grid.toRows)
private def box27686_28_gram2895_left : Option (Grid 12) := box27686_28_gram2895_leftRows.map Grid.ofRows
private theorem box27686_28_gram2895_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2895_run0 0 0 1 7 (-40392062809756) false = box27686_28_gram2895_left := by decide +kernel

private def box27686_28_gram2895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2895_run0 0 0 1 7 (-40392062809756) true).map Grid.toRows)
private def box27686_28_gram2895_right : Option (Grid 12) := box27686_28_gram2895_rightRows.map Grid.ofRows
private theorem box27686_28_gram2895_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2895_run0 0 0 1 7 (-40392062809756) true = box27686_28_gram2895_right := by decide +kernel

private def box27686_28_gram2896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2895_left.bind (run row27686Orientation.signs 32 0x61a58073a671762161a587a3a372a6717621321061a5a671a2712130321061a5a62176212130321061a5a6216152a271527140515431523150318230213032a750739143904376a275a15471a37153714371a27197317031))).map Grid.toRows)
private def box27686_28_gram2896_run0 : Option (Grid 12) := box27686_28_gram2896_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2896_run0_eq : (box27686_28_gram2895_left.bind (run row27686Orientation.signs 32 0x61a58073a671762161a587a3a372a6717621321061a5a671a2712130321061a5a62176212130321061a5a6216152a271527140515431523150318230213032a750739143904376a275a15471a37153714371a27197317031)) = box27686_28_gram2896_run0 := by decide +kernel

private def box27686_28_gram2896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2896_run0.bind (run row27686Orientation.signs 12 0x61a58073a671762161a587a3a372a6717621321061a5a671))).map Grid.toRows)
private def box27686_28_gram2896_run32 : Option (Grid 12) := box27686_28_gram2896_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2896_run32_eq : (box27686_28_gram2896_run0.bind (run row27686Orientation.signs 12 0x61a58073a671762161a587a3a372a6717621321061a5a671)) = box27686_28_gram2896_run32 := by decide +kernel

private theorem box27686_28_gram2896_run : box27686_28_gram2895_left.bind (run row27686Orientation.signs 44 0x61a58073a671762161a587a3a372a6717621321061a5a671a2712130321061a5a62176212130321061a5a6216152a271527140515431523150318230213032a750739143904376a275a15471a37153714371a27197317031) = box27686_28_gram2896_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61a58073a671762161a587a3a372a6717621321061a5a671a2712130321061a5a62176212130321061a5a6216152a271527140515431523150318230213032a750739143904376a275a15471a37153714371a27197317031 box27686_28_gram2896_run0_eq (box27686_28_gram2896_run32_eq)

private def box27686_28_gram2896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2896_run32 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram2896_left : Option (Grid 12) := box27686_28_gram2896_leftRows.map Grid.ofRows
private theorem box27686_28_gram2896_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2896_run32 0 0 1 10 (130234429369519) false = box27686_28_gram2896_left := by decide +kernel

private def box27686_28_gram2896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2896_run32 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram2896_right : Option (Grid 12) := box27686_28_gram2896_rightRows.map Grid.ofRows
private theorem box27686_28_gram2896_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2896_run32 0 0 1 10 (130234429369519) true = box27686_28_gram2896_right := by decide +kernel

private def box27686_28_gram2897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2896_left.bind (run row27686Orientation.signs 32 0x807387a280a270a2a082826182a086b996b898b661a58193807387a281a2a671967182618621762198a082a0a94086b998b661a58073975391439043a6719671537182614351405195418621762198a082a0a94061a587a3a073a37275a154a1a671a471a2718261a0517621))).map Grid.toRows)
private def box27686_28_gram2897_run0 : Option (Grid 12) := box27686_28_gram2897_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2897_run0_eq : (box27686_28_gram2896_left.bind (run row27686Orientation.signs 32 0x807387a280a270a2a082826182a086b996b898b661a58193807387a281a2a671967182618621762198a082a0a94086b998b661a58073975391439043a6719671537182614351405195418621762198a082a0a94061a587a3a073a37275a154a1a671a471a2718261a0517621)) = box27686_28_gram2897_run0 := by decide +kernel

private def box27686_28_gram2897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2897_run0.bind (run row27686Orientation.signs 22 0x807387a280a270a2a082826182a086b996b898b661a58193807387a281a2a671967182618621762198a082a0))).map Grid.toRows)
private def box27686_28_gram2897_run32 : Option (Grid 12) := box27686_28_gram2897_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2897_run32_eq : (box27686_28_gram2897_run0.bind (run row27686Orientation.signs 22 0x807387a280a270a2a082826182a086b996b898b661a58193807387a281a2a671967182618621762198a082a0)) = box27686_28_gram2897_run32 := by decide +kernel

private theorem box27686_28_gram2897_run : box27686_28_gram2896_left.bind (run row27686Orientation.signs 54 0x807387a280a270a2a082826182a086b996b898b661a58193807387a281a2a671967182618621762198a082a0a94086b998b661a58073975391439043a6719671537182614351405195418621762198a082a0a94061a587a3a073a37275a154a1a671a471a2718261a0517621) = box27686_28_gram2897_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x807387a280a270a2a082826182a086b996b898b661a58193807387a281a2a671967182618621762198a082a0a94086b998b661a58073975391439043a6719671537182614351405195418621762198a082a0a94061a587a3a073a37275a154a1a671a471a2718261a0517621 box27686_28_gram2897_run0_eq (box27686_28_gram2897_run32_eq)

def box27686_28_gram2897 : Tree 12 := .close 54 0x807387a280a270a2a082826182a086b996b898b661a58193807387a281a2a671967182618621762198a082a0a94086b998b661a58073975391439043a6719671537182614351405195418621762198a082a0a94061a587a3a073a37275a154a1a671a471a2718261a0517621
private theorem box27686_28_gram2897_checked : box27686_28_gram2897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2896_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2897_run (by decide +kernel)

private def box27686_28_gram2898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2896_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271))).map Grid.toRows)
private def box27686_28_gram2898_run0 : Option (Grid 12) := box27686_28_gram2898_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2898_run0_eq : (box27686_28_gram2896_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271)) = box27686_28_gram2898_run0 := by decide +kernel

private theorem box27686_28_gram2898_run : box27686_28_gram2896_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271) = box27686_28_gram2898_run0 :=
  box27686_28_gram2898_run0_eq

def box27686_28_gram2898 : Tree 12 := .close 5 0x321032a721a7a371a271
private theorem box27686_28_gram2898_checked : box27686_28_gram2898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2896_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2898_run (by decide +kernel)

def box27686_28_gram2896 : Tree 12 := .split 44 0x61a58073a671762161a587a3a372a6717621321061a5a671a2712130321061a5a62176212130321061a5a6216152a271527140515431523150318230213032a750739143904376a275a15471a37153714371a27197317031 1 10 (130234429369519) box27686_28_gram2897 box27686_28_gram2898
private theorem box27686_28_gram2896_checked : box27686_28_gram2896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2895_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2896_run box27686_28_gram2896_left_eq box27686_28_gram2896_right_eq box27686_28_gram2897_checked box27686_28_gram2898_checked

private def box27686_28_gram2899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2895_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271))).map Grid.toRows)
private def box27686_28_gram2899_run0 : Option (Grid 12) := box27686_28_gram2899_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2899_run0_eq : (box27686_28_gram2895_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271)) = box27686_28_gram2899_run0 := by decide +kernel

private theorem box27686_28_gram2899_run : box27686_28_gram2895_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271) = box27686_28_gram2899_run0 :=
  box27686_28_gram2899_run0_eq

def box27686_28_gram2899 : Tree 12 := .close 5 0x312032a721a7a371a271
private theorem box27686_28_gram2899_checked : box27686_28_gram2899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2895_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2899_run (by decide +kernel)

def box27686_28_gram2895 : Tree 12 := .split 5 0x21303210213032a7a371 1 7 (-40392062809756) box27686_28_gram2896 box27686_28_gram2899
private theorem box27686_28_gram2895_checked : box27686_28_gram2895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2894_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2895_run box27686_28_gram2895_left_eq box27686_28_gram2895_right_eq box27686_28_gram2896_checked box27686_28_gram2899_checked

private def box27686_28_gram2900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2894_right.bind (run row27686Orientation.signs 32 0x96b898b6967186217621983082302130321086b996b832a798b661a5967582a38073975391439043a3727032a27195415431a62186217621a32153214390983082302130321043a732a7617587a382a38273807391439043a372703252a1a271a451405154317621a32143902130321043a732a761a587a3904376a2a372a271a621a3212130321043a7a3726152a271527140515431523150314390213032a790435043a37153714371))).map Grid.toRows)
private def box27686_28_gram2900_run0 : Option (Grid 12) := box27686_28_gram2900_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2900_run0_eq : (box27686_28_gram2894_right.bind (run row27686Orientation.signs 32 0x96b898b6967186217621983082302130321086b996b832a798b661a5967582a38073975391439043a3727032a27195415431a62186217621a32153214390983082302130321043a732a7617587a382a38273807391439043a372703252a1a271a451405154317621a32143902130321043a732a761a587a3904376a2a372a271a621a3212130321043a7a3726152a271527140515431523150314390213032a790435043a37153714371)) = box27686_28_gram2900_run0 := by decide +kernel

private def box27686_28_gram2900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2900_run0.bind (run row27686Orientation.signs 32 0x96b898b6967186217621983082302130321086b996b832a798b661a5967582a38073975391439043a3727032a27195415431a62186217621a32153214390983082302130321043a732a7617587a382a38273807391439043a372703252a1a271a451405154317621a321))).map Grid.toRows)
private def box27686_28_gram2900_run32 : Option (Grid 12) := box27686_28_gram2900_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2900_run32_eq : (box27686_28_gram2900_run0.bind (run row27686Orientation.signs 32 0x96b898b6967186217621983082302130321086b996b832a798b661a5967582a38073975391439043a3727032a27195415431a62186217621a32153214390983082302130321043a732a7617587a382a38273807391439043a372703252a1a271a451405154317621a321)) = box27686_28_gram2900_run32 := by decide +kernel

private def box27686_28_gram2900_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2900_run32.bind (run row27686Orientation.signs 21 0x96b898b6967186217621983082302130321086b996b832a798b661a5967582a38073975391439043a372))).map Grid.toRows)
private def box27686_28_gram2900_run64 : Option (Grid 12) := box27686_28_gram2900_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2900_run64_eq : (box27686_28_gram2900_run32.bind (run row27686Orientation.signs 21 0x96b898b6967186217621983082302130321086b996b832a798b661a5967582a38073975391439043a372)) = box27686_28_gram2900_run64 := by decide +kernel

private theorem box27686_28_gram2900_run : box27686_28_gram2894_right.bind (run row27686Orientation.signs 85 0x96b898b6967186217621983082302130321086b996b832a798b661a5967582a38073975391439043a3727032a27195415431a62186217621a32153214390983082302130321043a732a7617587a382a38273807391439043a372703252a1a271a451405154317621a32143902130321043a732a761a587a3904376a2a372a271a621a3212130321043a7a3726152a271527140515431523150314390213032a790435043a37153714371) = box27686_28_gram2900_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x96b898b6967186217621983082302130321086b996b832a798b661a5967582a38073975391439043a3727032a27195415431a62186217621a32153214390983082302130321043a732a7617587a382a38273807391439043a372703252a1a271a451405154317621a32143902130321043a732a761a587a3904376a2a372a271a621a3212130321043a7a3726152a271527140515431523150314390213032a790435043a37153714371 box27686_28_gram2900_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x96b898b6967186217621983082302130321086b996b832a798b661a5967582a38073975391439043a3727032a27195415431a62186217621a32153214390983082302130321043a732a7617587a382a38273807391439043a372703252a1a271a451405154317621a321 box27686_28_gram2900_run32_eq (box27686_28_gram2900_run64_eq))

def box27686_28_gram2900 : Tree 12 := .close 85 0x96b898b6967186217621983082302130321086b996b832a798b661a5967582a38073975391439043a3727032a27195415431a62186217621a32153214390983082302130321043a732a7617587a382a38273807391439043a372703252a1a271a451405154317621a32143902130321043a732a761a587a3904376a2a372a271a621a3212130321043a7a3726152a271527140515431523150314390213032a790435043a37153714371
private theorem box27686_28_gram2900_checked : box27686_28_gram2900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2894_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2900_run (by decide +kernel)

def box27686_28_gram2894 : Tree 12 := .split 2 0x75a154a1 3 7 (126811997377039) box27686_28_gram2895 box27686_28_gram2900
private theorem box27686_28_gram2894_checked : box27686_28_gram2894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2893_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2894_run box27686_28_gram2894_left_eq box27686_28_gram2894_right_eq box27686_28_gram2895_checked box27686_28_gram2900_checked

private def box27686_28_gram2901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2893_right.bind (run row27686Orientation.signs 12 0x312021a7a2712130321032a7a3515341213032a754a1a371))).map Grid.toRows)
private def box27686_28_gram2901_run0 : Option (Grid 12) := box27686_28_gram2901_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2901_run0_eq : (box27686_28_gram2893_right.bind (run row27686Orientation.signs 12 0x312021a7a2712130321032a7a3515341213032a754a1a371)) = box27686_28_gram2901_run0 := by decide +kernel

private theorem box27686_28_gram2901_run : box27686_28_gram2893_right.bind (run row27686Orientation.signs 12 0x312021a7a2712130321032a7a3515341213032a754a1a371) = box27686_28_gram2901_run0 :=
  box27686_28_gram2901_run0_eq

def box27686_28_gram2901 : Tree 12 := .close 12 0x312021a7a2712130321032a7a3515341213032a754a1a371
private theorem box27686_28_gram2901_checked : box27686_28_gram2901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2893_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2901_run (by decide +kernel)

def box27686_28_gram2893 : Tree 12 := .split 8 0x321021303210213032a7a273a3714371 1 10 (141507325715165) box27686_28_gram2894 box27686_28_gram2901
private theorem box27686_28_gram2893_checked : box27686_28_gram2893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2891_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2893_run box27686_28_gram2893_left_eq box27686_28_gram2893_right_eq box27686_28_gram2894_checked box27686_28_gram2901_checked

def box27686_28_gram2891 : Tree 12 := .split 0 0x0 1 7 (-52005763360802) box27686_28_gram2892 box27686_28_gram2893
private theorem box27686_28_gram2891_checked : box27686_28_gram2891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2890_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2891_run box27686_28_gram2891_left_eq box27686_28_gram2891_right_eq box27686_28_gram2892_checked box27686_28_gram2893_checked

private def box27686_28_gram2902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2890_right.bind (run row27686Orientation.signs 4 0x307171a570937531))).map Grid.toRows)
private def box27686_28_gram2902_run0 : Option (Grid 12) := box27686_28_gram2902_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2902_run0_eq : (box27686_28_gram2890_right.bind (run row27686Orientation.signs 4 0x307171a570937531)) = box27686_28_gram2902_run0 := by decide +kernel

private theorem box27686_28_gram2902_run : box27686_28_gram2890_right.bind (run row27686Orientation.signs 4 0x307171a570937531) = box27686_28_gram2902_run0 :=
  box27686_28_gram2902_run0_eq

def box27686_28_gram2902 : Tree 12 := .close 4 0x307171a570937531
private theorem box27686_28_gram2902_checked : box27686_28_gram2902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2890_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2902_run (by decide +kernel)

def box27686_28_gram2890 : Tree 12 := .split 0 0x0 3 7 (138573812578753) box27686_28_gram2891 box27686_28_gram2902
private theorem box27686_28_gram2890_checked : box27686_28_gram2890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2889_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2890_run box27686_28_gram2890_left_eq box27686_28_gram2890_right_eq box27686_28_gram2891_checked box27686_28_gram2902_checked

private def box27686_28_gram2903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2889_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_28_gram2903_run0 : Option (Grid 12) := box27686_28_gram2903_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2903_run0_eq : (box27686_28_gram2889_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_28_gram2903_run0 := by decide +kernel

private theorem box27686_28_gram2903_run : box27686_28_gram2889_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_28_gram2903_run0 :=
  box27686_28_gram2903_run0_eq

def box27686_28_gram2903 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_28_gram2903_checked : box27686_28_gram2903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2889_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2903_run (by decide +kernel)

def box27686_28_gram2889 : Tree 12 := .split 0 0x0 1 10 (164053118406456) box27686_28_gram2890 box27686_28_gram2903
private theorem box27686_28_gram2889_checked : box27686_28_gram2889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2887_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2889_run box27686_28_gram2889_left_eq box27686_28_gram2889_right_eq box27686_28_gram2890_checked box27686_28_gram2903_checked

def box27686_28_gram2887 : Tree 12 := .split 0 0x0 1 7 (-75233164462893) box27686_28_gram2888 box27686_28_gram2889
private theorem box27686_28_gram2887_checked : box27686_28_gram2887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2886_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2887_run box27686_28_gram2887_left_eq box27686_28_gram2887_right_eq box27686_28_gram2888_checked box27686_28_gram2889_checked

private def box27686_28_gram2904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2886_right.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_28_gram2904_run0 : Option (Grid 12) := box27686_28_gram2904_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2904_run0_eq : (box27686_28_gram2886_right.bind (run row27686Orientation.signs 1 0x3271)) = box27686_28_gram2904_run0 := by decide +kernel

private theorem box27686_28_gram2904_run : box27686_28_gram2886_right.bind (run row27686Orientation.signs 1 0x3271) = box27686_28_gram2904_run0 :=
  box27686_28_gram2904_run0_eq

def box27686_28_gram2904 : Tree 12 := .close 1 0x3271
private theorem box27686_28_gram2904_checked : box27686_28_gram2904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2886_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2904_run (by decide +kernel)

def box27686_28_gram2886 : Tree 12 := .split 0 0x0 3 7 (162097442982182) box27686_28_gram2887 box27686_28_gram2904
theorem box27686_28_gram2886_checked : box27686_28_gram2886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2822_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2886_run box27686_28_gram2886_left_eq box27686_28_gram2886_right_eq box27686_28_gram2887_checked box27686_28_gram2904_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
