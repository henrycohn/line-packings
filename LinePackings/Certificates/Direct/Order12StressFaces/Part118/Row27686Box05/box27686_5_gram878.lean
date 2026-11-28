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
private def box27686_5_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram856_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_5_gram878_run0 : Option (Grid 12) := box27686_5_gram878_run0Rows.map Grid.ofRows
private theorem box27686_5_gram878_run0_eq : (box27686_5_gram856_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_5_gram878_run0 := by decide +kernel

private theorem box27686_5_gram878_run : box27686_5_gram856_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_5_gram878_run0 :=
  box27686_5_gram878_run0_eq

private def box27686_5_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram878_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram878_left : Option (Grid 12) := box27686_5_gram878_leftRows.map Grid.ofRows
private theorem box27686_5_gram878_left_eq : splitChild? row27686Orientation.signs box27686_5_gram878_run0 0 0 1 10 (134169114948800) false = box27686_5_gram878_left := by decide +kernel

private def box27686_5_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram878_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram878_right : Option (Grid 12) := box27686_5_gram878_rightRows.map Grid.ofRows
private theorem box27686_5_gram878_right_eq : splitChild? row27686Orientation.signs box27686_5_gram878_run0 0 0 1 10 (134169114948800) true = box27686_5_gram878_right := by decide +kernel

private def box27686_5_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram878_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_5_gram879_run0 : Option (Grid 12) := box27686_5_gram879_run0Rows.map Grid.ofRows
private theorem box27686_5_gram879_run0_eq : (box27686_5_gram878_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_5_gram879_run0 := by decide +kernel

private theorem box27686_5_gram879_run : box27686_5_gram878_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_5_gram879_run0 :=
  box27686_5_gram879_run0_eq

private def box27686_5_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram879_run0 0 0 3 7 (96085928685271) false).map Grid.toRows)
private def box27686_5_gram879_left : Option (Grid 12) := box27686_5_gram879_leftRows.map Grid.ofRows
private theorem box27686_5_gram879_left_eq : splitChild? row27686Orientation.signs box27686_5_gram879_run0 0 0 3 7 (96085928685271) false = box27686_5_gram879_left := by decide +kernel

private def box27686_5_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram879_run0 0 0 3 7 (96085928685271) true).map Grid.toRows)
private def box27686_5_gram879_right : Option (Grid 12) := box27686_5_gram879_rightRows.map Grid.ofRows
private theorem box27686_5_gram879_right_eq : splitChild? row27686Orientation.signs box27686_5_gram879_run0 0 0 3 7 (96085928685271) true = box27686_5_gram879_right := by decide +kernel

private def box27686_5_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram879_left.bind (run row27686Orientation.signs 7 0x40313270923043a7a273a3717031))).map Grid.toRows)
private def box27686_5_gram880_run0 : Option (Grid 12) := box27686_5_gram880_run0Rows.map Grid.ofRows
private theorem box27686_5_gram880_run0_eq : (box27686_5_gram879_left.bind (run row27686Orientation.signs 7 0x40313270923043a7a273a3717031)) = box27686_5_gram880_run0 := by decide +kernel

private theorem box27686_5_gram880_run : box27686_5_gram879_left.bind (run row27686Orientation.signs 7 0x40313270923043a7a273a3717031) = box27686_5_gram880_run0 :=
  box27686_5_gram880_run0_eq

private def box27686_5_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram880_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram880_left : Option (Grid 12) := box27686_5_gram880_leftRows.map Grid.ofRows
private theorem box27686_5_gram880_left_eq : splitChild? row27686Orientation.signs box27686_5_gram880_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram880_left := by decide +kernel

private def box27686_5_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram880_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram880_right : Option (Grid 12) := box27686_5_gram880_rightRows.map Grid.ofRows
private theorem box27686_5_gram880_right_eq : splitChild? row27686Orientation.signs box27686_5_gram880_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram880_right := by decide +kernel

private def box27686_5_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram880_left.bind (run row27686Orientation.signs 18 0x9840819384a098408073403184a0327084a787a380a3a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_5_gram881_run0 : Option (Grid 12) := box27686_5_gram881_run0Rows.map Grid.ofRows
private theorem box27686_5_gram881_run0_eq : (box27686_5_gram880_left.bind (run row27686Orientation.signs 18 0x9840819384a098408073403184a0327084a787a380a3a0739143a072a471a37143717031)) = box27686_5_gram881_run0 := by decide +kernel

private theorem box27686_5_gram881_run : box27686_5_gram880_left.bind (run row27686Orientation.signs 18 0x9840819384a098408073403184a0327084a787a380a3a0739143a072a471a37143717031) = box27686_5_gram881_run0 :=
  box27686_5_gram881_run0_eq

private def box27686_5_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram881_run0 0 0 1 10 (122381268963715) false).map Grid.toRows)
private def box27686_5_gram881_left : Option (Grid 12) := box27686_5_gram881_leftRows.map Grid.ofRows
private theorem box27686_5_gram881_left_eq : splitChild? row27686Orientation.signs box27686_5_gram881_run0 0 0 1 10 (122381268963715) false = box27686_5_gram881_left := by decide +kernel

private def box27686_5_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram881_run0 0 0 1 10 (122381268963715) true).map Grid.toRows)
private def box27686_5_gram881_right : Option (Grid 12) := box27686_5_gram881_rightRows.map Grid.ofRows
private theorem box27686_5_gram881_right_eq : splitChild? row27686Orientation.signs box27686_5_gram881_run0 0 0 1 10 (122381268963715) true = box27686_5_gram881_right := by decide +kernel

private def box27686_5_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram881_left.bind (run row27686Orientation.signs 32 0x60828072607276816081867182618621762186b996b861a59672a621862192a061a5a2732173a6537692635292a032a09840632021a7a273827352736072847184a032a082a7a273807397537692967287a1a05170519541503192a032a0a94084938193a273a0735073975395439143547153719541403143a7a983978387a175a154a1a471a371))).map Grid.toRows)
private def box27686_5_gram882_run0 : Option (Grid 12) := box27686_5_gram882_run0Rows.map Grid.ofRows
private theorem box27686_5_gram882_run0_eq : (box27686_5_gram881_left.bind (run row27686Orientation.signs 32 0x60828072607276816081867182618621762186b996b861a59672a621862192a061a5a2732173a6537692635292a032a09840632021a7a273827352736072847184a032a082a7a273807397537692967287a1a05170519541503192a032a0a94084938193a273a0735073975395439143547153719541403143a7a983978387a175a154a1a471a371)) = box27686_5_gram882_run0 := by decide +kernel

private def box27686_5_gram882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram882_run0.bind (run row27686Orientation.signs 32 0x60828072607276816081867182618621762186b996b861a59672a621862192a061a5a2732173a6537692635292a032a09840632021a7a273827352736072847184a032a082a7a273))).map Grid.toRows)
private def box27686_5_gram882_run32 : Option (Grid 12) := box27686_5_gram882_run32Rows.map Grid.ofRows
private theorem box27686_5_gram882_run32_eq : (box27686_5_gram882_run0.bind (run row27686Orientation.signs 32 0x60828072607276816081867182618621762186b996b861a59672a621862192a061a5a2732173a6537692635292a032a09840632021a7a273827352736072847184a032a082a7a273)) = box27686_5_gram882_run32 := by decide +kernel

private def box27686_5_gram882_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram882_run32.bind (run row27686Orientation.signs 4 0x6082807260727681))).map Grid.toRows)
private def box27686_5_gram882_run64 : Option (Grid 12) := box27686_5_gram882_run64Rows.map Grid.ofRows
private theorem box27686_5_gram882_run64_eq : (box27686_5_gram882_run32.bind (run row27686Orientation.signs 4 0x6082807260727681)) = box27686_5_gram882_run64 := by decide +kernel

private theorem box27686_5_gram882_run : box27686_5_gram881_left.bind (run row27686Orientation.signs 68 0x60828072607276816081867182618621762186b996b861a59672a621862192a061a5a2732173a6537692635292a032a09840632021a7a273827352736072847184a032a082a7a273807397537692967287a1a05170519541503192a032a0a94084938193a273a0735073975395439143547153719541403143a7a983978387a175a154a1a471a371) = box27686_5_gram882_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x60828072607276816081867182618621762186b996b861a59672a621862192a061a5a2732173a6537692635292a032a09840632021a7a273827352736072847184a032a082a7a273807397537692967287a1a05170519541503192a032a0a94084938193a273a0735073975395439143547153719541403143a7a983978387a175a154a1a471a371 box27686_5_gram882_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x60828072607276816081867182618621762186b996b861a59672a621862192a061a5a2732173a6537692635292a032a09840632021a7a273827352736072847184a032a082a7a273 box27686_5_gram882_run32_eq (box27686_5_gram882_run64_eq))

def box27686_5_gram882 : Tree 12 := .close 68 0x60828072607276816081867182618621762186b996b861a59672a621862192a061a5a2732173a6537692635292a032a09840632021a7a273827352736072847184a032a082a7a273807397537692967287a1a05170519541503192a032a0a94084938193a273a0735073975395439143547153719541403143a7a983978387a175a154a1a471a371
private theorem box27686_5_gram882_checked : box27686_5_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram881_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram882_run (by decide +kernel)

private def box27686_5_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram881_right.bind (run row27686Orientation.signs 20 0x8176617587a3a372a2717621a3212130321021a761a5a271a621213032a721a761a5a27375a1a371))).map Grid.toRows)
private def box27686_5_gram883_run0 : Option (Grid 12) := box27686_5_gram883_run0Rows.map Grid.ofRows
private theorem box27686_5_gram883_run0_eq : (box27686_5_gram881_right.bind (run row27686Orientation.signs 20 0x8176617587a3a372a2717621a3212130321021a761a5a271a621213032a721a761a5a27375a1a371)) = box27686_5_gram883_run0 := by decide +kernel

private theorem box27686_5_gram883_run : box27686_5_gram881_right.bind (run row27686Orientation.signs 20 0x8176617587a3a372a2717621a3212130321021a761a5a271a621213032a721a761a5a27375a1a371) = box27686_5_gram883_run0 :=
  box27686_5_gram883_run0_eq

def box27686_5_gram883 : Tree 12 := .close 20 0x8176617587a3a372a2717621a3212130321021a761a5a271a621213032a721a761a5a27375a1a371
private theorem box27686_5_gram883_checked : box27686_5_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram881_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram883_run (by decide +kernel)

def box27686_5_gram881 : Tree 12 := .split 18 0x9840819384a098408073403184a0327084a787a380a3a0739143a072a471a37143717031 1 10 (122381268963715) box27686_5_gram882 box27686_5_gram883
private theorem box27686_5_gram881_checked : box27686_5_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram880_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram881_run box27686_5_gram881_left_eq box27686_5_gram881_right_eq box27686_5_gram882_checked box27686_5_gram883_checked

private def box27686_5_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram880_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762196b821a7617587a3a2738173a37287a18671762198a02130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a37232a0a9402130321021a7a2739143a07253719541403132a02130321043a732a7a974a2732173a0739143a072607287a175a15471a3714371765197417031))).map Grid.toRows)
private def box27686_5_gram884_run0 : Option (Grid 12) := box27686_5_gram884_run0Rows.map Grid.ofRows
private theorem box27686_5_gram884_run0_eq : (box27686_5_gram880_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762196b821a7617587a3a2738173a37287a18671762198a02130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a37232a0a9402130321021a7a2739143a07253719541403132a02130321043a732a7a974a2732173a0739143a072607287a175a15471a3714371765197417031)) = box27686_5_gram884_run0 := by decide +kernel

private def box27686_5_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram884_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762196b821a7617587a3a2738173a37287a18671762198a02130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753))).map Grid.toRows)
private def box27686_5_gram884_run32 : Option (Grid 12) := box27686_5_gram884_run32Rows.map Grid.ofRows
private theorem box27686_5_gram884_run32_eq : (box27686_5_gram884_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762196b821a7617587a3a2738173a37287a18671762198a02130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753)) = box27686_5_gram884_run32 := by decide +kernel

private def box27686_5_gram884_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram884_run32.bind (run row27686Orientation.signs 9 0x63b996b8b39898b6967186716371762196b8))).map Grid.toRows)
private def box27686_5_gram884_run64 : Option (Grid 12) := box27686_5_gram884_run64Rows.map Grid.ofRows
private theorem box27686_5_gram884_run64_eq : (box27686_5_gram884_run32.bind (run row27686Orientation.signs 9 0x63b996b8b39898b6967186716371762196b8)) = box27686_5_gram884_run64 := by decide +kernel

private theorem box27686_5_gram884_run : box27686_5_gram880_right.bind (run row27686Orientation.signs 73 0x63b996b8b39898b6967186716371762196b821a7617587a3a2738173a37287a18671762198a02130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a37232a0a9402130321021a7a2739143a07253719541403132a02130321043a732a7a974a2732173a0739143a072607287a175a15471a3714371765197417031) = box27686_5_gram884_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x63b996b8b39898b6967186716371762196b821a7617587a3a2738173a37287a18671762198a02130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a37232a0a9402130321021a7a2739143a07253719541403132a02130321043a732a7a974a2732173a0739143a072607287a175a15471a3714371765197417031 box27686_5_gram884_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b6967186716371762196b821a7617587a3a2738173a37287a18671762198a02130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753 box27686_5_gram884_run32_eq (box27686_5_gram884_run64_eq))

def box27686_5_gram884 : Tree 12 := .close 73 0x63b996b8b39898b6967186716371762196b821a7617587a3a2738173a37287a18671762198a02130321021a761a587a3a2738173a0738073a6537653a372a072635221306320321021a787a3a27352739753a37232a0a9402130321021a7a2739143a07253719541403132a02130321043a732a7a974a2732173a0739143a072607287a175a15471a3714371765197417031
private theorem box27686_5_gram884_checked : box27686_5_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram880_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram884_run (by decide +kernel)

def box27686_5_gram880 : Tree 12 := .split 7 0x40313270923043a7a273a3717031 1 7 (-28078501083034) box27686_5_gram881 box27686_5_gram884
private theorem box27686_5_gram880_checked : box27686_5_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram879_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram880_run box27686_5_gram880_left_eq box27686_5_gram880_right_eq box27686_5_gram881_checked box27686_5_gram884_checked

private def box27686_5_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram879_right.bind (run row27686Orientation.signs 5 0xa273327043a7a3717031))).map Grid.toRows)
private def box27686_5_gram885_run0 : Option (Grid 12) := box27686_5_gram885_run0Rows.map Grid.ofRows
private theorem box27686_5_gram885_run0_eq : (box27686_5_gram879_right.bind (run row27686Orientation.signs 5 0xa273327043a7a3717031)) = box27686_5_gram885_run0 := by decide +kernel

private theorem box27686_5_gram885_run : box27686_5_gram879_right.bind (run row27686Orientation.signs 5 0xa273327043a7a3717031) = box27686_5_gram885_run0 :=
  box27686_5_gram885_run0_eq

private def box27686_5_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram885_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram885_left : Option (Grid 12) := box27686_5_gram885_leftRows.map Grid.ofRows
private theorem box27686_5_gram885_left_eq : splitChild? row27686Orientation.signs box27686_5_gram885_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram885_left := by decide +kernel

private def box27686_5_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram885_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram885_right : Option (Grid 12) := box27686_5_gram885_rightRows.map Grid.ofRows
private theorem box27686_5_gram885_right_eq : splitChild? row27686Orientation.signs box27686_5_gram885_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram885_right := by decide +kernel

private def box27686_5_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram885_left.bind (run row27686Orientation.signs 32 0xa09898b6967598a3a98397838073a37286717621a321a9402130321021a761a587a3a073a3729571a271a62121306120321021a7819397536072a271954198a0a9402130321021a78073765354715371a27140312130632032a787a3a0739143a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_5_gram886_run0 : Option (Grid 12) := box27686_5_gram886_run0Rows.map Grid.ofRows
private theorem box27686_5_gram886_run0_eq : (box27686_5_gram885_left.bind (run row27686Orientation.signs 32 0xa09898b6967598a3a98397838073a37286717621a321a9402130321021a761a587a3a073a3729571a271a62121306120321021a7819397536072a271954198a0a9402130321021a78073765354715371a27140312130632032a787a3a0739143a072607275a1a471a37143717031)) = box27686_5_gram886_run0 := by decide +kernel

private def box27686_5_gram886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram886_run0.bind (run row27686Orientation.signs 23 0xa09898b6967598a3a98397838073a37286717621a321a9402130321021a761a587a3a073a3729571a271a6212130))).map Grid.toRows)
private def box27686_5_gram886_run32 : Option (Grid 12) := box27686_5_gram886_run32Rows.map Grid.ofRows
private theorem box27686_5_gram886_run32_eq : (box27686_5_gram886_run0.bind (run row27686Orientation.signs 23 0xa09898b6967598a3a98397838073a37286717621a321a9402130321021a761a587a3a073a3729571a271a6212130)) = box27686_5_gram886_run32 := by decide +kernel

private theorem box27686_5_gram886_run : box27686_5_gram885_left.bind (run row27686Orientation.signs 55 0xa09898b6967598a3a98397838073a37286717621a321a9402130321021a761a587a3a073a3729571a271a62121306120321021a7819397536072a271954198a0a9402130321021a78073765354715371a27140312130632032a787a3a0739143a072607275a1a471a37143717031) = box27686_5_gram886_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa09898b6967598a3a98397838073a37286717621a321a9402130321021a761a587a3a073a3729571a271a62121306120321021a7819397536072a271954198a0a9402130321021a78073765354715371a27140312130632032a787a3a0739143a072607275a1a471a37143717031 box27686_5_gram886_run0_eq (box27686_5_gram886_run32_eq)

def box27686_5_gram886 : Tree 12 := .close 55 0xa09898b6967598a3a98397838073a37286717621a321a9402130321021a761a587a3a073a3729571a271a62121306120321021a7819397536072a271954198a0a9402130321021a78073765354715371a27140312130632032a787a3a0739143a072607275a1a471a37143717031
private theorem box27686_5_gram886_checked : box27686_5_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram885_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram886_run (by decide +kernel)

private def box27686_5_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram885_right.bind (run row27686Orientation.signs 9 0x312021a7a273a372a2713271213032a7a371))).map Grid.toRows)
private def box27686_5_gram887_run0 : Option (Grid 12) := box27686_5_gram887_run0Rows.map Grid.ofRows
private theorem box27686_5_gram887_run0_eq : (box27686_5_gram885_right.bind (run row27686Orientation.signs 9 0x312021a7a273a372a2713271213032a7a371)) = box27686_5_gram887_run0 := by decide +kernel

private theorem box27686_5_gram887_run : box27686_5_gram885_right.bind (run row27686Orientation.signs 9 0x312021a7a273a372a2713271213032a7a371) = box27686_5_gram887_run0 :=
  box27686_5_gram887_run0_eq

def box27686_5_gram887 : Tree 12 := .close 9 0x312021a7a273a372a2713271213032a7a371
private theorem box27686_5_gram887_checked : box27686_5_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram885_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram887_run (by decide +kernel)

def box27686_5_gram885 : Tree 12 := .split 5 0xa273327043a7a3717031 1 7 (-28078501083034) box27686_5_gram886 box27686_5_gram887
private theorem box27686_5_gram885_checked : box27686_5_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram879_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram885_run box27686_5_gram885_left_eq box27686_5_gram885_right_eq box27686_5_gram886_checked box27686_5_gram887_checked

def box27686_5_gram879 : Tree 12 := .split 1 0xa471 3 7 (96085928685271) box27686_5_gram880 box27686_5_gram885
private theorem box27686_5_gram879_checked : box27686_5_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram878_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram879_run box27686_5_gram879_left_eq box27686_5_gram879_right_eq box27686_5_gram880_checked box27686_5_gram885_checked

private def box27686_5_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram878_right.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_5_gram888_run0 : Option (Grid 12) := box27686_5_gram888_run0Rows.map Grid.ofRows
private theorem box27686_5_gram888_run0_eq : (box27686_5_gram878_right.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a271213032a7a273a371)) = box27686_5_gram888_run0 := by decide +kernel

private theorem box27686_5_gram888_run : box27686_5_gram878_right.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a271213032a7a273a371) = box27686_5_gram888_run0 :=
  box27686_5_gram888_run0_eq

def box27686_5_gram888 : Tree 12 := .close 24 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a271213032a7a273a371
private theorem box27686_5_gram888_checked : box27686_5_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram878_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram888_run (by decide +kernel)

def box27686_5_gram878 : Tree 12 := .split 2 0x32707031 1 10 (134169114948800) box27686_5_gram879 box27686_5_gram888
theorem box27686_5_gram878_checked : box27686_5_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram856_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram878_run box27686_5_gram878_left_eq box27686_5_gram878_right_eq box27686_5_gram879_checked box27686_5_gram888_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
