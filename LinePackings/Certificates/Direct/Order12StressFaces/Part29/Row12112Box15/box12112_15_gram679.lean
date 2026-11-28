module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_15_gram679_run : box12112_15_gram678_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram678_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram678_left

private def box12112_15_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram678_left 0 0 2 3 (77726958092976) false).map Grid.toRows)
private def box12112_15_gram679_left : Option (Grid 12) := box12112_15_gram679_leftRows.map Grid.ofRows
private theorem box12112_15_gram679_left_eq : splitChild? row12112Orientation.signs box12112_15_gram678_left 0 0 2 3 (77726958092976) false = box12112_15_gram679_left := by decide +kernel

private def box12112_15_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram678_left 0 0 2 3 (77726958092976) true).map Grid.toRows)
private def box12112_15_gram679_right : Option (Grid 12) := box12112_15_gram679_rightRows.map Grid.ofRows
private theorem box12112_15_gram679_right_eq : splitChild? row12112Orientation.signs box12112_15_gram678_left 0 0 2 3 (77726958092976) true = box12112_15_gram679_right := by decide +kernel

private def box12112_15_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram679_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_15_gram680_run0 : Option (Grid 12) := box12112_15_gram680_run0Rows.map Grid.ofRows
private theorem box12112_15_gram680_run0_eq : (box12112_15_gram679_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_15_gram680_run0 := by decide +kernel

private theorem box12112_15_gram680_run : box12112_15_gram679_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_15_gram680_run0 :=
  box12112_15_gram680_run0_eq

private def box12112_15_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram680_run0 0 0 3 6 (158936709298090) false).map Grid.toRows)
private def box12112_15_gram680_left : Option (Grid 12) := box12112_15_gram680_leftRows.map Grid.ofRows
private theorem box12112_15_gram680_left_eq : splitChild? row12112Orientation.signs box12112_15_gram680_run0 0 0 3 6 (158936709298090) false = box12112_15_gram680_left := by decide +kernel

private def box12112_15_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram680_run0 0 0 3 6 (158936709298090) true).map Grid.toRows)
private def box12112_15_gram680_right : Option (Grid 12) := box12112_15_gram680_rightRows.map Grid.ofRows
private theorem box12112_15_gram680_right_eq : splitChild? row12112Orientation.signs box12112_15_gram680_run0 0 0 3 6 (158936709298090) true = box12112_15_gram680_right := by decide +kernel

private def box12112_15_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram680_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263))).map Grid.toRows)
private def box12112_15_gram681_run0 : Option (Grid 12) := box12112_15_gram681_run0Rows.map Grid.ofRows
private theorem box12112_15_gram681_run0_eq : (box12112_15_gram680_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263)) = box12112_15_gram681_run0 := by decide +kernel

private def box12112_15_gram681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram681_run0.bind (run row12112Orientation.signs 18 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6))).map Grid.toRows)
private def box12112_15_gram681_run32 : Option (Grid 12) := box12112_15_gram681_run32Rows.map Grid.ofRows
private theorem box12112_15_gram681_run32_eq : (box12112_15_gram681_run0.bind (run row12112Orientation.signs 18 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6)) = box12112_15_gram681_run32 := by decide +kernel

private theorem box12112_15_gram681_run : box12112_15_gram680_left.bind (run row12112Orientation.signs 50 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263) = box12112_15_gram681_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263 box12112_15_gram681_run0_eq (box12112_15_gram681_run32_eq)

private def box12112_15_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram681_run32 0 0 2 8 (-160479671668762) false).map Grid.toRows)
private def box12112_15_gram681_left : Option (Grid 12) := box12112_15_gram681_leftRows.map Grid.ofRows
private theorem box12112_15_gram681_left_eq : splitChild? row12112Orientation.signs box12112_15_gram681_run32 0 0 2 8 (-160479671668762) false = box12112_15_gram681_left := by decide +kernel

private def box12112_15_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram681_run32 0 0 2 8 (-160479671668762) true).map Grid.toRows)
private def box12112_15_gram681_right : Option (Grid 12) := box12112_15_gram681_rightRows.map Grid.ofRows
private theorem box12112_15_gram681_right_eq : splitChild? row12112Orientation.signs box12112_15_gram681_run32 0 0 2 8 (-160479671668762) true = box12112_15_gram681_right := by decide +kernel

private def box12112_15_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram681_left.bind (run row12112Orientation.signs 16 0x803232b6b387b873b362b38732b6b873b263b362b38732b63285b873b263b362))).map Grid.toRows)
private def box12112_15_gram682_run0 : Option (Grid 12) := box12112_15_gram682_run0Rows.map Grid.ofRows
private theorem box12112_15_gram682_run0_eq : (box12112_15_gram681_left.bind (run row12112Orientation.signs 16 0x803232b6b387b873b362b38732b6b873b263b362b38732b63285b873b263b362)) = box12112_15_gram682_run0 := by decide +kernel

private theorem box12112_15_gram682_run : box12112_15_gram681_left.bind (run row12112Orientation.signs 16 0x803232b6b387b873b362b38732b6b873b263b362b38732b63285b873b263b362) = box12112_15_gram682_run0 :=
  box12112_15_gram682_run0_eq

def box12112_15_gram682 : Tree 12 := .close 16 0x803232b6b387b873b362b38732b6b873b263b362b38732b63285b873b263b362
private theorem box12112_15_gram682_checked : box12112_15_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram681_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram682_run (by decide +kernel)

private def box12112_15_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram681_right.bind (run row12112Orientation.signs 15 0xb38732b6b873b263b362b38732b6b873b263b362b387b873b2636582b362))).map Grid.toRows)
private def box12112_15_gram683_run0 : Option (Grid 12) := box12112_15_gram683_run0Rows.map Grid.ofRows
private theorem box12112_15_gram683_run0_eq : (box12112_15_gram681_right.bind (run row12112Orientation.signs 15 0xb38732b6b873b263b362b38732b6b873b263b362b387b873b2636582b362)) = box12112_15_gram683_run0 := by decide +kernel

private theorem box12112_15_gram683_run : box12112_15_gram681_right.bind (run row12112Orientation.signs 15 0xb38732b6b873b263b362b38732b6b873b263b362b387b873b2636582b362) = box12112_15_gram683_run0 :=
  box12112_15_gram683_run0_eq

private def box12112_15_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram683_run0 0 0 3 6 (135033378750147) false).map Grid.toRows)
private def box12112_15_gram683_left : Option (Grid 12) := box12112_15_gram683_leftRows.map Grid.ofRows
private theorem box12112_15_gram683_left_eq : splitChild? row12112Orientation.signs box12112_15_gram683_run0 0 0 3 6 (135033378750147) false = box12112_15_gram683_left := by decide +kernel

private def box12112_15_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram683_run0 0 0 3 6 (135033378750147) true).map Grid.toRows)
private def box12112_15_gram683_right : Option (Grid 12) := box12112_15_gram683_rightRows.map Grid.ofRows
private theorem box12112_15_gram683_right_eq : splitChild? row12112Orientation.signs box12112_15_gram683_run0 0 0 3 6 (135033378750147) true = box12112_15_gram683_right := by decide +kernel

private def box12112_15_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram683_left.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b13271325132a94143212130421053b8a2b832b6a8b542a5a19472b3b583b873b263b372b362a152513243914031a2b893b632b6a8b57285b583b873b5637563b263b3729172b36265324391b980213053b832b6728576b372b3b873b5637563b263b063b3729172b362b0629062653260329271213093b632b65186728576b372b386737563b26381639172b36276326532613221305120b38732b6728576b372b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b67683b873b263b362))).map Grid.toRows)
private def box12112_15_gram684_run0 : Option (Grid 12) := box12112_15_gram684_run0Rows.map Grid.ofRows
private theorem box12112_15_gram684_run0_eq : (box12112_15_gram683_left.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b13271325132a94143212130421053b8a2b832b6a8b542a5a19472b3b583b873b263b372b362a152513243914031a2b893b632b6a8b57285b583b873b5637563b263b3729172b36265324391b980213053b832b6728576b372b3b873b5637563b263b063b3729172b362b0629062653260329271213093b632b65186728576b372b386737563b26381639172b36276326532613221305120b38732b6728576b372b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b67683b873b263b362)) = box12112_15_gram684_run0 := by decide +kernel

private def box12112_15_gram684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram684_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b13271325132a94143212130421053b8a2b832b6a8b542a5a19472b3b583b873b263b372b362a152513243914031a2b893b632b6a8b57285b583b873b5637563b263b3729172b36265324391b980213053b832b6728576b372b3b873b5637563b263b063b3729172b362b0629062653260329271213093b632b65186728576b372b386737563b263))).map Grid.toRows)
private def box12112_15_gram684_run32 : Option (Grid 12) := box12112_15_gram684_run32Rows.map Grid.ofRows
private theorem box12112_15_gram684_run32_eq : (box12112_15_gram684_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b13271325132a94143212130421053b8a2b832b6a8b542a5a19472b3b583b873b263b372b362a152513243914031a2b893b632b6a8b57285b583b873b5637563b263b3729172b36265324391b980213053b832b6728576b372b3b873b5637563b263b063b3729172b362b0629062653260329271213093b632b65186728576b372b386737563b263)) = box12112_15_gram684_run32 := by decide +kernel

private def box12112_15_gram684_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram684_run32.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b13271325132a94143212130421053b8a2b832b6a8b542a5a19472b3b583b873b263b372b362a152513243914031a2b893b632b6a8b57285b583b873b5637563b263b3729172b362))).map Grid.toRows)
private def box12112_15_gram684_run64 : Option (Grid 12) := box12112_15_gram684_run64Rows.map Grid.ofRows
private theorem box12112_15_gram684_run64_eq : (box12112_15_gram684_run32.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b432b13271325132a94143212130421053b8a2b832b6a8b542a5a19472b3b583b873b263b372b362a152513243914031a2b893b632b6a8b57285b583b873b5637563b263b3729172b362)) = box12112_15_gram684_run64 := by decide +kernel

private def box12112_15_gram684_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram684_run64.bind (run row12112Orientation.signs 10 0xb1a4a194b1729172a152b432b13271325132a941))).map Grid.toRows)
private def box12112_15_gram684_run96 : Option (Grid 12) := box12112_15_gram684_run96Rows.map Grid.ofRows
private theorem box12112_15_gram684_run96_eq : (box12112_15_gram684_run64.bind (run row12112Orientation.signs 10 0xb1a4a194b1729172a152b432b13271325132a941)) = box12112_15_gram684_run96 := by decide +kernel

private theorem box12112_15_gram684_run : box12112_15_gram683_left.bind (run row12112Orientation.signs 106 0xb1a4a194b1729172a152b432b13271325132a94143212130421053b8a2b832b6a8b542a5a19472b3b583b873b263b372b362a152513243914031a2b893b632b6a8b57285b583b873b5637563b263b3729172b36265324391b980213053b832b6728576b372b3b873b5637563b263b063b3729172b362b0629062653260329271213093b632b65186728576b372b386737563b26381639172b36276326532613221305120b38732b6728576b372b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b67683b873b263b362) = box12112_15_gram684_run96 :=
  run_from_eq row12112Orientation.signs 32 74 0xb1a4a194b1729172a152b432b13271325132a94143212130421053b8a2b832b6a8b542a5a19472b3b583b873b263b372b362a152513243914031a2b893b632b6a8b57285b583b873b5637563b263b3729172b36265324391b980213053b832b6728576b372b3b873b5637563b263b063b3729172b362b0629062653260329271213093b632b65186728576b372b386737563b26381639172b36276326532613221305120b38732b6728576b372b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b67683b873b263b362 box12112_15_gram684_run0_eq (run_from_eq row12112Orientation.signs 32 42 0xb1a4a194b1729172a152b432b13271325132a94143212130421053b8a2b832b6a8b542a5a19472b3b583b873b263b372b362a152513243914031a2b893b632b6a8b57285b583b873b5637563b263b3729172b36265324391b980213053b832b6728576b372b3b873b5637563b263b063b3729172b362b0629062653260329271213093b632b65186728576b372b386737563b263 box12112_15_gram684_run32_eq (run_from_eq row12112Orientation.signs 32 10 0xb1a4a194b1729172a152b432b13271325132a94143212130421053b8a2b832b6a8b542a5a19472b3b583b873b263b372b362a152513243914031a2b893b632b6a8b57285b583b873b5637563b263b3729172b362 box12112_15_gram684_run64_eq (box12112_15_gram684_run96_eq)))

def box12112_15_gram684 : Tree 12 := .close 106 0xb1a4a194b1729172a152b432b13271325132a94143212130421053b8a2b832b6a8b542a5a19472b3b583b873b263b372b362a152513243914031a2b893b632b6a8b57285b583b873b5637563b263b3729172b36265324391b980213053b832b6728576b372b3b873b5637563b263b063b3729172b362b0629062653260329271213093b632b65186728576b372b386737563b26381639172b36276326532613221305120b38732b6728576b372b3b8737563b2635063b36265326032b38732b6b873b2637263b362b38732b67683b873b263b362
private theorem box12112_15_gram684_checked : box12112_15_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram683_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram684_run (by decide +kernel)

private def box12112_15_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram683_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_15_gram685_run0 : Option (Grid 12) := box12112_15_gram685_run0Rows.map Grid.ofRows
private theorem box12112_15_gram685_run0_eq : (box12112_15_gram683_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_15_gram685_run0 := by decide +kernel

private theorem box12112_15_gram685_run : box12112_15_gram683_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_15_gram685_run0 :=
  box12112_15_gram685_run0_eq

def box12112_15_gram685 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_15_gram685_checked : box12112_15_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram683_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram685_run (by decide +kernel)

def box12112_15_gram683 : Tree 12 := .split 15 0xb38732b6b873b263b362b38732b6b873b263b362b387b873b2636582b362 3 6 (135033378750147) box12112_15_gram684 box12112_15_gram685
private theorem box12112_15_gram683_checked : box12112_15_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram681_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram683_run box12112_15_gram683_left_eq box12112_15_gram683_right_eq box12112_15_gram684_checked box12112_15_gram685_checked

def box12112_15_gram681 : Tree 12 := .split 50 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b263 2 8 (-160479671668762) box12112_15_gram682 box12112_15_gram683
private theorem box12112_15_gram681_checked : box12112_15_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram680_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram681_run box12112_15_gram681_left_eq box12112_15_gram681_right_eq box12112_15_gram682_checked box12112_15_gram683_checked

private def box12112_15_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram680_right.bind (run row12112Orientation.signs 5 0x86528265658386737630))).map Grid.toRows)
private def box12112_15_gram686_run0 : Option (Grid 12) := box12112_15_gram686_run0Rows.map Grid.ofRows
private theorem box12112_15_gram686_run0_eq : (box12112_15_gram680_right.bind (run row12112Orientation.signs 5 0x86528265658386737630)) = box12112_15_gram686_run0 := by decide +kernel

private theorem box12112_15_gram686_run : box12112_15_gram680_right.bind (run row12112Orientation.signs 5 0x86528265658386737630) = box12112_15_gram686_run0 :=
  box12112_15_gram686_run0_eq

def box12112_15_gram686 : Tree 12 := .close 5 0x86528265658386737630
private theorem box12112_15_gram686_checked : box12112_15_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram680_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram686_run (by decide +kernel)

def box12112_15_gram680 : Tree 12 := .split 1 0x6032 3 6 (158936709298090) box12112_15_gram681 box12112_15_gram686
private theorem box12112_15_gram680_checked : box12112_15_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram679_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram680_run box12112_15_gram680_left_eq box12112_15_gram680_right_eq box12112_15_gram681_checked box12112_15_gram686_checked

private def box12112_15_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram679_right.bind (run row12112Orientation.signs 17 0x32106582813261322130321072838673823121303210213061203210425372302130))).map Grid.toRows)
private def box12112_15_gram687_run0 : Option (Grid 12) := box12112_15_gram687_run0Rows.map Grid.ofRows
private theorem box12112_15_gram687_run0_eq : (box12112_15_gram679_right.bind (run row12112Orientation.signs 17 0x32106582813261322130321072838673823121303210213061203210425372302130)) = box12112_15_gram687_run0 := by decide +kernel

private theorem box12112_15_gram687_run : box12112_15_gram679_right.bind (run row12112Orientation.signs 17 0x32106582813261322130321072838673823121303210213061203210425372302130) = box12112_15_gram687_run0 :=
  box12112_15_gram687_run0_eq

private def box12112_15_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram687_run0 0 0 3 6 (158936709298090) false).map Grid.toRows)
private def box12112_15_gram687_left : Option (Grid 12) := box12112_15_gram687_leftRows.map Grid.ofRows
private theorem box12112_15_gram687_left_eq : splitChild? row12112Orientation.signs box12112_15_gram687_run0 0 0 3 6 (158936709298090) false = box12112_15_gram687_left := by decide +kernel

private def box12112_15_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram687_run0 0 0 3 6 (158936709298090) true).map Grid.toRows)
private def box12112_15_gram687_right : Option (Grid 12) := box12112_15_gram687_rightRows.map Grid.ofRows
private theorem box12112_15_gram687_right_eq : splitChild? row12112Orientation.signs box12112_15_gram687_run0 0 0 3 6 (158936709298090) true = box12112_15_gram687_right := by decide +kernel

private def box12112_15_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram687_left.bind (run row12112Orientation.signs 19 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b387b873b3629271b173b263))).map Grid.toRows)
private def box12112_15_gram688_run0 : Option (Grid 12) := box12112_15_gram688_run0Rows.map Grid.ofRows
private theorem box12112_15_gram688_run0_eq : (box12112_15_gram687_left.bind (run row12112Orientation.signs 19 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b387b873b3629271b173b263)) = box12112_15_gram688_run0 := by decide +kernel

private theorem box12112_15_gram688_run : box12112_15_gram687_left.bind (run row12112Orientation.signs 19 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b387b873b3629271b173b263) = box12112_15_gram688_run0 :=
  box12112_15_gram688_run0_eq

private def box12112_15_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram688_run0 0 0 3 6 (135033378750147) false).map Grid.toRows)
private def box12112_15_gram688_left : Option (Grid 12) := box12112_15_gram688_leftRows.map Grid.ofRows
private theorem box12112_15_gram688_left_eq : splitChild? row12112Orientation.signs box12112_15_gram688_run0 0 0 3 6 (135033378750147) false = box12112_15_gram688_left := by decide +kernel

private def box12112_15_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram688_run0 0 0 3 6 (135033378750147) true).map Grid.toRows)
private def box12112_15_gram688_right : Option (Grid 12) := box12112_15_gram688_rightRows.map Grid.ofRows
private theorem box12112_15_gram688_right_eq : splitChild? row12112Orientation.signs box12112_15_gram688_run0 0 0 3 6 (135033378750147) true = box12112_15_gram688_right := by decide +kernel

private def box12112_15_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram688_left.bind (run row12112Orientation.signs 15 0x439193629271752172857563726351325186768386739162516265326132))).map Grid.toRows)
private def box12112_15_gram689_run0 : Option (Grid 12) := box12112_15_gram689_run0Rows.map Grid.ofRows
private theorem box12112_15_gram689_run0_eq : (box12112_15_gram688_left.bind (run row12112Orientation.signs 15 0x439193629271752172857563726351325186768386739162516265326132)) = box12112_15_gram689_run0 := by decide +kernel

private theorem box12112_15_gram689_run : box12112_15_gram688_left.bind (run row12112Orientation.signs 15 0x439193629271752172857563726351325186768386739162516265326132) = box12112_15_gram689_run0 :=
  box12112_15_gram689_run0_eq

private def box12112_15_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram689_run0 0 0 2 8 (-133323438334055) false).map Grid.toRows)
private def box12112_15_gram689_left : Option (Grid 12) := box12112_15_gram689_leftRows.map Grid.ofRows
private theorem box12112_15_gram689_left_eq : splitChild? row12112Orientation.signs box12112_15_gram689_run0 0 0 2 8 (-133323438334055) false = box12112_15_gram689_left := by decide +kernel

private def box12112_15_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram689_run0 0 0 2 8 (-133323438334055) true).map Grid.toRows)
private def box12112_15_gram689_right : Option (Grid 12) := box12112_15_gram689_rightRows.map Grid.ofRows
private theorem box12112_15_gram689_right_eq : splitChild? row12112Orientation.signs box12112_15_gram689_run0 0 0 2 8 (-133323438334055) true = box12112_15_gram689_right := by decide +kernel

private def box12112_15_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram689_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_15_gram690_run0 : Option (Grid 12) := box12112_15_gram690_run0Rows.map Grid.ofRows
private theorem box12112_15_gram690_run0_eq : (box12112_15_gram689_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_15_gram690_run0 := by decide +kernel

private theorem box12112_15_gram690_run : box12112_15_gram689_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_15_gram690_run0 :=
  box12112_15_gram690_run0_eq

def box12112_15_gram690 : Tree 12 := .close 1 0x8032
private theorem box12112_15_gram690_checked : box12112_15_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram689_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram690_run (by decide +kernel)

private def box12112_15_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram689_right.bind (run row12112Orientation.signs 5 0xb263b372b3627285b263))).map Grid.toRows)
private def box12112_15_gram691_run0 : Option (Grid 12) := box12112_15_gram691_run0Rows.map Grid.ofRows
private theorem box12112_15_gram691_run0_eq : (box12112_15_gram689_right.bind (run row12112Orientation.signs 5 0xb263b372b3627285b263)) = box12112_15_gram691_run0 := by decide +kernel

private theorem box12112_15_gram691_run : box12112_15_gram689_right.bind (run row12112Orientation.signs 5 0xb263b372b3627285b263) = box12112_15_gram691_run0 :=
  box12112_15_gram691_run0_eq

private def box12112_15_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram691_run0 0 0 2 3 (90307699342357) false).map Grid.toRows)
private def box12112_15_gram691_left : Option (Grid 12) := box12112_15_gram691_leftRows.map Grid.ofRows
private theorem box12112_15_gram691_left_eq : splitChild? row12112Orientation.signs box12112_15_gram691_run0 0 0 2 3 (90307699342357) false = box12112_15_gram691_left := by decide +kernel

private def box12112_15_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram691_run0 0 0 2 3 (90307699342357) true).map Grid.toRows)
private def box12112_15_gram691_right : Option (Grid 12) := box12112_15_gram691_rightRows.map Grid.ofRows
private theorem box12112_15_gram691_right_eq : splitChild? row12112Orientation.signs box12112_15_gram691_run0 0 0 2 3 (90307699342357) true = box12112_15_gram691_right := by decide +kernel

private def box12112_15_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram691_left.bind (run row12112Orientation.signs 26 0xb1a4a194b172a152b4324321a2b8a8b572b3b583b873b563b263b372b36243916521421072b3b263b372b3629162613251322130))).map Grid.toRows)
private def box12112_15_gram692_run0 : Option (Grid 12) := box12112_15_gram692_run0Rows.map Grid.ofRows
private theorem box12112_15_gram692_run0_eq : (box12112_15_gram691_left.bind (run row12112Orientation.signs 26 0xb1a4a194b172a152b4324321a2b8a8b572b3b583b873b563b263b372b36243916521421072b3b263b372b3629162613251322130)) = box12112_15_gram692_run0 := by decide +kernel

private theorem box12112_15_gram692_run : box12112_15_gram691_left.bind (run row12112Orientation.signs 26 0xb1a4a194b172a152b4324321a2b8a8b572b3b583b873b563b263b372b36243916521421072b3b263b372b3629162613251322130) = box12112_15_gram692_run0 :=
  box12112_15_gram692_run0_eq

def box12112_15_gram692 : Tree 12 := .close 26 0xb1a4a194b172a152b4324321a2b8a8b572b3b583b873b563b263b372b36243916521421072b3b263b372b3629162613251322130
private theorem box12112_15_gram692_checked : box12112_15_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram691_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram692_run (by decide +kernel)

private def box12112_15_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram691_right.bind (run row12112Orientation.signs 32 0x917474b2b241b4217421b48042304210b873b263b0638453b372b172b3624251843174314031432121304210321072837183b263425353825182b3729162b0628132613260322130))).map Grid.toRows)
private def box12112_15_gram693_run0 : Option (Grid 12) := box12112_15_gram693_run0Rows.map Grid.ofRows
private theorem box12112_15_gram693_run0_eq : (box12112_15_gram691_right.bind (run row12112Orientation.signs 32 0x917474b2b241b4217421b48042304210b873b263b0638453b372b172b3624251843174314031432121304210321072837183b263425353825182b3729162b0628132613260322130)) = box12112_15_gram693_run0 := by decide +kernel

private def box12112_15_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram693_run0.bind (run row12112Orientation.signs 4 0x917474b2b241b421))).map Grid.toRows)
private def box12112_15_gram693_run32 : Option (Grid 12) := box12112_15_gram693_run32Rows.map Grid.ofRows
private theorem box12112_15_gram693_run32_eq : (box12112_15_gram693_run0.bind (run row12112Orientation.signs 4 0x917474b2b241b421)) = box12112_15_gram693_run32 := by decide +kernel

private theorem box12112_15_gram693_run : box12112_15_gram691_right.bind (run row12112Orientation.signs 36 0x917474b2b241b4217421b48042304210b873b263b0638453b372b172b3624251843174314031432121304210321072837183b263425353825182b3729162b0628132613260322130) = box12112_15_gram693_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x917474b2b241b4217421b48042304210b873b263b0638453b372b172b3624251843174314031432121304210321072837183b263425353825182b3729162b0628132613260322130 box12112_15_gram693_run0_eq (box12112_15_gram693_run32_eq)

def box12112_15_gram693 : Tree 12 := .close 36 0x917474b2b241b4217421b48042304210b873b263b0638453b372b172b3624251843174314031432121304210321072837183b263425353825182b3729162b0628132613260322130
private theorem box12112_15_gram693_checked : box12112_15_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram691_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram693_run (by decide +kernel)

def box12112_15_gram691 : Tree 12 := .split 5 0xb263b372b3627285b263 2 3 (90307699342357) box12112_15_gram692 box12112_15_gram693
private theorem box12112_15_gram691_checked : box12112_15_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram689_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram691_run box12112_15_gram691_left_eq box12112_15_gram691_right_eq box12112_15_gram692_checked box12112_15_gram693_checked

def box12112_15_gram689 : Tree 12 := .split 15 0x439193629271752172857563726351325186768386739162516265326132 2 8 (-133323438334055) box12112_15_gram690 box12112_15_gram691
private theorem box12112_15_gram689_checked : box12112_15_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram688_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram689_run box12112_15_gram689_left_eq box12112_15_gram689_right_eq box12112_15_gram690_checked box12112_15_gram691_checked

private def box12112_15_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram688_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b8a3b793b632b6b286a8b57285b5839583b873b0738453b362b03282314031432121304210a7b8b38732b6b5865386b8738673b2634253b3624391403176216521b38793b65386b2867285b873867375637263b36265325132439182317621b980b38793b6538651867683b8738673b2638163b063b36291625162b06290626532613260327621))).map Grid.toRows)
private def box12112_15_gram694_run0 : Option (Grid 12) := box12112_15_gram694_run0Rows.map Grid.ofRows
private theorem box12112_15_gram694_run0_eq : (box12112_15_gram688_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b8a3b793b632b6b286a8b57285b5839583b873b0738453b362b03282314031432121304210a7b8b38732b6b5865386b8738673b2634253b3624391403176216521b38793b65386b2867285b873867375637263b36265325132439182317621b980b38793b6538651867683b8738673b2638163b063b36291625162b06290626532613260327621)) = box12112_15_gram694_run0 := by decide +kernel

private def box12112_15_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram694_run0.bind (run row12112Orientation.signs 32 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b8a3b793b632b6b286a8b57285b5839583b873b0738453b362b03282314031432121304210a7b8b38732b6b5865386b8738673b2634253b3624391403176216521b38793b65386))).map Grid.toRows)
private def box12112_15_gram694_run32 : Option (Grid 12) := box12112_15_gram694_run32Rows.map Grid.ofRows
private theorem box12112_15_gram694_run32_eq : (box12112_15_gram694_run0.bind (run row12112Orientation.signs 32 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b8a3b793b632b6b286a8b57285b5839583b873b0738453b362b03282314031432121304210a7b8b38732b6b5865386b8738673b2634253b3624391403176216521b38793b65386)) = box12112_15_gram694_run32 := by decide +kernel

private def box12112_15_gram694_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram694_run32.bind (run row12112Orientation.signs 17 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b8a3b793b632b6))).map Grid.toRows)
private def box12112_15_gram694_run64 : Option (Grid 12) := box12112_15_gram694_run64Rows.map Grid.ofRows
private theorem box12112_15_gram694_run64_eq : (box12112_15_gram694_run32.bind (run row12112Orientation.signs 17 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b8a3b793b632b6)) = box12112_15_gram694_run64 := by decide +kernel

private theorem box12112_15_gram694_run : box12112_15_gram688_right.bind (run row12112Orientation.signs 81 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b8a3b793b632b6b286a8b57285b5839583b873b0738453b362b03282314031432121304210a7b8b38732b6b5865386b8738673b2634253b3624391403176216521b38793b65386b2867285b873867375637263b36265325132439182317621b980b38793b6538651867683b8738673b2638163b063b36291625162b06290626532613260327621) = box12112_15_gram694_run64 :=
  run_from_eq row12112Orientation.signs 32 49 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b8a3b793b632b6b286a8b57285b5839583b873b0738453b362b03282314031432121304210a7b8b38732b6b5865386b8738673b2634253b3624391403176216521b38793b65386b2867285b873867375637263b36265325132439182317621b980b38793b6538651867683b8738673b2638163b063b36291625162b06290626532613260327621 box12112_15_gram694_run0_eq (run_from_eq row12112Orientation.signs 32 17 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b8a3b793b632b6b286a8b57285b5839583b873b0738453b362b03282314031432121304210a7b8b38732b6b5865386b8738673b2634253b3624391403176216521b38793b65386 box12112_15_gram694_run32_eq (box12112_15_gram694_run64_eq))

def box12112_15_gram694 : Tree 12 := .close 81 0xb1a4a194a953b1729162a152b13261325132b48021303210a3b8a2b8a3b793b632b6b286a8b57285b5839583b873b0738453b362b03282314031432121304210a7b8b38732b6b5865386b8738673b2634253b3624391403176216521b38793b65386b2867285b873867375637263b36265325132439182317621b980b38793b6538651867683b8738673b2638163b063b36291625162b06290626532613260327621
private theorem box12112_15_gram694_checked : box12112_15_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram688_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram694_run (by decide +kernel)

def box12112_15_gram688 : Tree 12 := .split 19 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b387b873b3629271b173b263 3 6 (135033378750147) box12112_15_gram689 box12112_15_gram694
private theorem box12112_15_gram688_checked : box12112_15_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram687_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram688_run box12112_15_gram688_left_eq box12112_15_gram688_right_eq box12112_15_gram689_checked box12112_15_gram694_checked

private def box12112_15_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram687_right.bind (run row12112Orientation.signs 4 0x8652658386737621))).map Grid.toRows)
private def box12112_15_gram695_run0 : Option (Grid 12) := box12112_15_gram695_run0Rows.map Grid.ofRows
private theorem box12112_15_gram695_run0_eq : (box12112_15_gram687_right.bind (run row12112Orientation.signs 4 0x8652658386737621)) = box12112_15_gram695_run0 := by decide +kernel

private theorem box12112_15_gram695_run : box12112_15_gram687_right.bind (run row12112Orientation.signs 4 0x8652658386737621) = box12112_15_gram695_run0 :=
  box12112_15_gram695_run0_eq

def box12112_15_gram695 : Tree 12 := .close 4 0x8652658386737621
private theorem box12112_15_gram695_checked : box12112_15_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram687_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram695_run (by decide +kernel)

def box12112_15_gram687 : Tree 12 := .split 17 0x32106582813261322130321072838673823121303210213061203210425372302130 3 6 (158936709298090) box12112_15_gram688 box12112_15_gram695
private theorem box12112_15_gram687_checked : box12112_15_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram679_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram687_run box12112_15_gram687_left_eq box12112_15_gram687_right_eq box12112_15_gram688_checked box12112_15_gram695_checked

def box12112_15_gram679 : Tree 12 := .split 0 0x0 2 3 (77726958092976) box12112_15_gram680 box12112_15_gram687
theorem box12112_15_gram679_checked : box12112_15_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram678_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram679_run box12112_15_gram679_left_eq box12112_15_gram679_right_eq box12112_15_gram680_checked box12112_15_gram687_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
