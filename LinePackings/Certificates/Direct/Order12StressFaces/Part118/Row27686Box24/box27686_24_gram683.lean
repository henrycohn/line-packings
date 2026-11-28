module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram683_run : box27686_24_gram682_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram682_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram682_left

private def box27686_24_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram682_left 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram683_left : Option (Grid 12) := box27686_24_gram683_leftRows.map Grid.ofRows
private theorem box27686_24_gram683_left_eq : splitChild? row27686Orientation.signs box27686_24_gram682_left 0 0 1 7 (-83406183512807) false = box27686_24_gram683_left := by decide +kernel

private def box27686_24_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram682_left 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram683_right : Option (Grid 12) := box27686_24_gram683_rightRows.map Grid.ofRows
private theorem box27686_24_gram683_right_eq : splitChild? row27686Orientation.signs box27686_24_gram682_left 0 0 1 7 (-83406183512807) true = box27686_24_gram683_right := by decide +kernel

private def box27686_24_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram683_left.bind (run row27686Orientation.signs 32 0x849398408493984084939840849398408493984084935031984080915371a940914075a3849384738073537198314031327087a375a3a073914375a1a471a371637143717031))).map Grid.toRows)
private def box27686_24_gram684_run0 : Option (Grid 12) := box27686_24_gram684_run0Rows.map Grid.ofRows
private theorem box27686_24_gram684_run0_eq : (box27686_24_gram683_left.bind (run row27686Orientation.signs 32 0x849398408493984084939840849398408493984084935031984080915371a940914075a3849384738073537198314031327087a375a3a073914375a1a471a371637143717031)) = box27686_24_gram684_run0 := by decide +kernel

private def box27686_24_gram684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram684_run0.bind (run row27686Orientation.signs 3 0x849398408493))).map Grid.toRows)
private def box27686_24_gram684_run32 : Option (Grid 12) := box27686_24_gram684_run32Rows.map Grid.ofRows
private theorem box27686_24_gram684_run32_eq : (box27686_24_gram684_run0.bind (run row27686Orientation.signs 3 0x849398408493)) = box27686_24_gram684_run32 := by decide +kernel

private theorem box27686_24_gram684_run : box27686_24_gram683_left.bind (run row27686Orientation.signs 35 0x849398408493984084939840849398408493984084935031984080915371a940914075a3849384738073537198314031327087a375a3a073914375a1a471a371637143717031) = box27686_24_gram684_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x849398408493984084939840849398408493984084935031984080915371a940914075a3849384738073537198314031327087a375a3a073914375a1a471a371637143717031 box27686_24_gram684_run0_eq (box27686_24_gram684_run32_eq)

private def box27686_24_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram684_run32 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram684_left : Option (Grid 12) := box27686_24_gram684_leftRows.map Grid.ofRows
private theorem box27686_24_gram684_left_eq : splitChild? row27686Orientation.signs box27686_24_gram684_run32 0 0 1 10 (128860601135484) false = box27686_24_gram684_left := by decide +kernel

private def box27686_24_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram684_run32 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram684_right : Option (Grid 12) := box27686_24_gram684_rightRows.map Grid.ofRows
private theorem box27686_24_gram684_right_eq : splitChild? row27686Orientation.signs box27686_24_gram684_run32 0 0 1 10 (128860601135484) true = box27686_24_gram684_right := by decide +kernel

private def box27686_24_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram684_left.bind (run row27686Orientation.signs 32 0x90656094957497a375a390a3a9839683a083a0736492a382807260727681648142818261862186b996b898b695b696a564a561a5a693b573956286b996b8b7839671862186b996b882738173769296718741862186b996b88273817376929671847187418621a94096b890a3827381737692967184718741862196b861a592a382738173a65376536352847187418621a940b39842a761a590a39873a2738273527381732173a65363528471a05187413270a9409740b7949574917490a38493a983978352738173a073507384717051874150313270a9409840632087a384938173605284715471537170519741a341984084a787a390a380a38493a9835273a0738073507387a175a1a471a371a3419840))).map Grid.toRows)
private def box27686_24_gram685_run0 : Option (Grid 12) := box27686_24_gram685_run0Rows.map Grid.ofRows
private theorem box27686_24_gram685_run0_eq : (box27686_24_gram684_left.bind (run row27686Orientation.signs 32 0x90656094957497a375a390a3a9839683a083a0736492a382807260727681648142818261862186b996b898b695b696a564a561a5a693b573956286b996b8b7839671862186b996b882738173769296718741862186b996b88273817376929671847187418621a94096b890a3827381737692967184718741862196b861a592a382738173a65376536352847187418621a940b39842a761a590a39873a2738273527381732173a65363528471a05187413270a9409740b7949574917490a38493a983978352738173a073507384717051874150313270a9409840632087a384938173605284715471537170519741a341984084a787a390a380a38493a9835273a0738073507387a175a1a471a371a3419840)) = box27686_24_gram685_run0 := by decide +kernel

private def box27686_24_gram685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram685_run0.bind (run row27686Orientation.signs 32 0x90656094957497a375a390a3a9839683a083a0736492a382807260727681648142818261862186b996b898b695b696a564a561a5a693b573956286b996b8b7839671862186b996b882738173769296718741862186b996b88273817376929671847187418621a94096b890a3827381737692967184718741862196b861a592a382738173a65376536352847187418621a940b39842a761a590a39873a2738273527381732173a65363528471a05187413270a9409740b7949574917490a38493a983978352738173a0735073847170518741))).map Grid.toRows)
private def box27686_24_gram685_run32 : Option (Grid 12) := box27686_24_gram685_run32Rows.map Grid.ofRows
private theorem box27686_24_gram685_run32_eq : (box27686_24_gram685_run0.bind (run row27686Orientation.signs 32 0x90656094957497a375a390a3a9839683a083a0736492a382807260727681648142818261862186b996b898b695b696a564a561a5a693b573956286b996b8b7839671862186b996b882738173769296718741862186b996b88273817376929671847187418621a94096b890a3827381737692967184718741862196b861a592a382738173a65376536352847187418621a940b39842a761a590a39873a2738273527381732173a65363528471a05187413270a9409740b7949574917490a38493a983978352738173a0735073847170518741)) = box27686_24_gram685_run32 := by decide +kernel

private def box27686_24_gram685_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram685_run32.bind (run row27686Orientation.signs 32 0x90656094957497a375a390a3a9839683a083a0736492a382807260727681648142818261862186b996b898b695b696a564a561a5a693b573956286b996b8b7839671862186b996b882738173769296718741862186b996b88273817376929671847187418621a94096b890a3827381737692967184718741862196b861a592a382738173a65376536352847187418621a940))).map Grid.toRows)
private def box27686_24_gram685_run64 : Option (Grid 12) := box27686_24_gram685_run64Rows.map Grid.ofRows
private theorem box27686_24_gram685_run64_eq : (box27686_24_gram685_run32.bind (run row27686Orientation.signs 32 0x90656094957497a375a390a3a9839683a083a0736492a382807260727681648142818261862186b996b898b695b696a564a561a5a693b573956286b996b8b7839671862186b996b882738173769296718741862186b996b88273817376929671847187418621a94096b890a3827381737692967184718741862196b861a592a382738173a65376536352847187418621a940)) = box27686_24_gram685_run64 := by decide +kernel

private def box27686_24_gram685_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram685_run64.bind (run row27686Orientation.signs 32 0x90656094957497a375a390a3a9839683a083a0736492a382807260727681648142818261862186b996b898b695b696a564a561a5a693b573956286b996b8b7839671862186b996b882738173769296718741))).map Grid.toRows)
private def box27686_24_gram685_run96 : Option (Grid 12) := box27686_24_gram685_run96Rows.map Grid.ofRows
private theorem box27686_24_gram685_run96_eq : (box27686_24_gram685_run64.bind (run row27686Orientation.signs 32 0x90656094957497a375a390a3a9839683a083a0736492a382807260727681648142818261862186b996b898b695b696a564a561a5a693b573956286b996b8b7839671862186b996b882738173769296718741)) = box27686_24_gram685_run96 := by decide +kernel

private def box27686_24_gram685_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram685_run96.bind (run row27686Orientation.signs 9 0x90656094957497a375a390a3a9839683a083))).map Grid.toRows)
private def box27686_24_gram685_run128 : Option (Grid 12) := box27686_24_gram685_run128Rows.map Grid.ofRows
private theorem box27686_24_gram685_run128_eq : (box27686_24_gram685_run96.bind (run row27686Orientation.signs 9 0x90656094957497a375a390a3a9839683a083)) = box27686_24_gram685_run128 := by decide +kernel

private theorem box27686_24_gram685_run : box27686_24_gram684_left.bind (run row27686Orientation.signs 137 0x90656094957497a375a390a3a9839683a083a0736492a382807260727681648142818261862186b996b898b695b696a564a561a5a693b573956286b996b8b7839671862186b996b882738173769296718741862186b996b88273817376929671847187418621a94096b890a3827381737692967184718741862196b861a592a382738173a65376536352847187418621a940b39842a761a590a39873a2738273527381732173a65363528471a05187413270a9409740b7949574917490a38493a983978352738173a073507384717051874150313270a9409840632087a384938173605284715471537170519741a341984084a787a390a380a38493a9835273a0738073507387a175a1a471a371a3419840) = box27686_24_gram685_run128 :=
  run_from_eq row27686Orientation.signs 32 105 0x90656094957497a375a390a3a9839683a083a0736492a382807260727681648142818261862186b996b898b695b696a564a561a5a693b573956286b996b8b7839671862186b996b882738173769296718741862186b996b88273817376929671847187418621a94096b890a3827381737692967184718741862196b861a592a382738173a65376536352847187418621a940b39842a761a590a39873a2738273527381732173a65363528471a05187413270a9409740b7949574917490a38493a983978352738173a073507384717051874150313270a9409840632087a384938173605284715471537170519741a341984084a787a390a380a38493a9835273a0738073507387a175a1a471a371a3419840 box27686_24_gram685_run0_eq (run_from_eq row27686Orientation.signs 32 73 0x90656094957497a375a390a3a9839683a083a0736492a382807260727681648142818261862186b996b898b695b696a564a561a5a693b573956286b996b8b7839671862186b996b882738173769296718741862186b996b88273817376929671847187418621a94096b890a3827381737692967184718741862196b861a592a382738173a65376536352847187418621a940b39842a761a590a39873a2738273527381732173a65363528471a05187413270a9409740b7949574917490a38493a983978352738173a0735073847170518741 box27686_24_gram685_run32_eq (run_from_eq row27686Orientation.signs 32 41 0x90656094957497a375a390a3a9839683a083a0736492a382807260727681648142818261862186b996b898b695b696a564a561a5a693b573956286b996b8b7839671862186b996b882738173769296718741862186b996b88273817376929671847187418621a94096b890a3827381737692967184718741862196b861a592a382738173a65376536352847187418621a940 box27686_24_gram685_run64_eq (run_from_eq row27686Orientation.signs 32 9 0x90656094957497a375a390a3a9839683a083a0736492a382807260727681648142818261862186b996b898b695b696a564a561a5a693b573956286b996b8b7839671862186b996b882738173769296718741 box27686_24_gram685_run96_eq (box27686_24_gram685_run128_eq))))

def box27686_24_gram685 : Tree 12 := .close 137 0x90656094957497a375a390a3a9839683a083a0736492a382807260727681648142818261862186b996b898b695b696a564a561a5a693b573956286b996b8b7839671862186b996b882738173769296718741862186b996b88273817376929671847187418621a94096b890a3827381737692967184718741862196b861a592a382738173a65376536352847187418621a940b39842a761a590a39873a2738273527381732173a65363528471a05187413270a9409740b7949574917490a38493a983978352738173a073507384717051874150313270a9409840632087a384938173605284715471537170519741a341984084a787a390a380a38493a9835273a0738073507387a175a1a471a371a3419840
private theorem box27686_24_gram685_checked : box27686_24_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram684_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram685_run (by decide +kernel)

private def box27686_24_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram684_right.bind (run row27686Orientation.signs 15 0x98406320849360528471a341984084a787a35273807387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram686_run0 : Option (Grid 12) := box27686_24_gram686_run0Rows.map Grid.ofRows
private theorem box27686_24_gram686_run0_eq : (box27686_24_gram684_right.bind (run row27686Orientation.signs 15 0x98406320849360528471a341984084a787a35273807387a175a1a471a371)) = box27686_24_gram686_run0 := by decide +kernel

private theorem box27686_24_gram686_run : box27686_24_gram684_right.bind (run row27686Orientation.signs 15 0x98406320849360528471a341984084a787a35273807387a175a1a471a371) = box27686_24_gram686_run0 :=
  box27686_24_gram686_run0_eq

private def box27686_24_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram686_run0 0 0 3 7 (1530655426605) false).map Grid.toRows)
private def box27686_24_gram686_left : Option (Grid 12) := box27686_24_gram686_leftRows.map Grid.ofRows
private theorem box27686_24_gram686_left_eq : splitChild? row27686Orientation.signs box27686_24_gram686_run0 0 0 3 7 (1530655426605) false = box27686_24_gram686_left := by decide +kernel

private def box27686_24_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram686_run0 0 0 3 7 (1530655426605) true).map Grid.toRows)
private def box27686_24_gram686_right : Option (Grid 12) := box27686_24_gram686_rightRows.map Grid.ofRows
private theorem box27686_24_gram686_right_eq : splitChild? row27686Orientation.signs box27686_24_gram686_run0 0 0 3 7 (1530655426605) true = box27686_24_gram686_right := by decide +kernel

private def box27686_24_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram686_left.bind (run row27686Orientation.signs 26 0x61a575a3a621a940974061a597a390a3a983a2732173a073a65376536352a34140313270a940984080739143a371537143717031))).map Grid.toRows)
private def box27686_24_gram687_run0 : Option (Grid 12) := box27686_24_gram687_run0Rows.map Grid.ofRows
private theorem box27686_24_gram687_run0_eq : (box27686_24_gram686_left.bind (run row27686Orientation.signs 26 0x61a575a3a621a940974061a597a390a3a983a2732173a073a65376536352a34140313270a940984080739143a371537143717031)) = box27686_24_gram687_run0 := by decide +kernel

private theorem box27686_24_gram687_run : box27686_24_gram686_left.bind (run row27686Orientation.signs 26 0x61a575a3a621a940974061a597a390a3a983a2732173a073a65376536352a34140313270a940984080739143a371537143717031) = box27686_24_gram687_run0 :=
  box27686_24_gram687_run0_eq

private def box27686_24_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram687_run0 0 0 1 7 (-89087985715642) false).map Grid.toRows)
private def box27686_24_gram687_left : Option (Grid 12) := box27686_24_gram687_leftRows.map Grid.ofRows
private theorem box27686_24_gram687_left_eq : splitChild? row27686Orientation.signs box27686_24_gram687_run0 0 0 1 7 (-89087985715642) false = box27686_24_gram687_left := by decide +kernel

private def box27686_24_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram687_run0 0 0 1 7 (-89087985715642) true).map Grid.toRows)
private def box27686_24_gram687_right : Option (Grid 12) := box27686_24_gram687_rightRows.map Grid.ofRows
private theorem box27686_24_gram687_right_eq : splitChild? row27686Orientation.signs box27686_24_gram687_run0 0 0 1 7 (-89087985715642) true = box27686_24_gram687_right := by decide +kernel

private def box27686_24_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram687_left.bind (run row27686Orientation.signs 27 0x529696a5957497839873527395625471a62192a03270a94061a587a390a3a983a27352732173a07375a19671a471a37153717031a621))).map Grid.toRows)
private def box27686_24_gram688_run0 : Option (Grid 12) := box27686_24_gram688_run0Rows.map Grid.ofRows
private theorem box27686_24_gram688_run0_eq : (box27686_24_gram687_left.bind (run row27686Orientation.signs 27 0x529696a5957497839873527395625471a62192a03270a94061a587a390a3a983a27352732173a07375a19671a471a37153717031a621)) = box27686_24_gram688_run0 := by decide +kernel

private theorem box27686_24_gram688_run : box27686_24_gram687_left.bind (run row27686Orientation.signs 27 0x529696a5957497839873527395625471a62192a03270a94061a587a390a3a983a27352732173a07375a19671a471a37153717031a621) = box27686_24_gram688_run0 :=
  box27686_24_gram688_run0_eq

def box27686_24_gram688 : Tree 12 := .close 27 0x529696a5957497839873527395625471a62192a03270a94061a587a390a3a983a27352732173a07375a19671a471a37153717031a621
private theorem box27686_24_gram688_checked : box27686_24_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram687_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram688_run (by decide +kernel)

private def box27686_24_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram687_right.bind (run row27686Orientation.signs 31 0x529696a5a67592a3a69352739562635296719571537192a03270a9409740914075a390a3a983a2735273a07376539143635275a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram689_run0 : Option (Grid 12) := box27686_24_gram689_run0Rows.map Grid.ofRows
private theorem box27686_24_gram689_run0_eq : (box27686_24_gram687_right.bind (run row27686Orientation.signs 31 0x529696a5a67592a3a69352739562635296719571537192a03270a9409740914075a390a3a983a2735273a07376539143635275a1a471a371537143717031)) = box27686_24_gram689_run0 := by decide +kernel

private theorem box27686_24_gram689_run : box27686_24_gram687_right.bind (run row27686Orientation.signs 31 0x529696a5a67592a3a69352739562635296719571537192a03270a9409740914075a390a3a983a2735273a07376539143635275a1a471a371537143717031) = box27686_24_gram689_run0 :=
  box27686_24_gram689_run0_eq

def box27686_24_gram689 : Tree 12 := .close 31 0x529696a5a67592a3a69352739562635296719571537192a03270a9409740914075a390a3a983a2735273a07376539143635275a1a471a371537143717031
private theorem box27686_24_gram689_checked : box27686_24_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram687_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram689_run (by decide +kernel)

def box27686_24_gram687 : Tree 12 := .split 26 0x61a575a3a621a940974061a597a390a3a983a2732173a073a65376536352a34140313270a940984080739143a371537143717031 1 7 (-89087985715642) box27686_24_gram688 box27686_24_gram689
private theorem box27686_24_gram687_checked : box27686_24_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram686_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram687_run box27686_24_gram687_left_eq box27686_24_gram687_right_eq box27686_24_gram688_checked box27686_24_gram689_checked

private def box27686_24_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram686_right.bind (run row27686Orientation.signs 32 0x529696a5a6939562967196b8862161a59873957382738173769263528741a62192a0a940974061a592a390a3a273527381732173a65363524031327087a38493a9835273a073a37153714371973170313270))).map Grid.toRows)
private def box27686_24_gram690_run0 : Option (Grid 12) := box27686_24_gram690_run0Rows.map Grid.ofRows
private theorem box27686_24_gram690_run0_eq : (box27686_24_gram686_right.bind (run row27686Orientation.signs 32 0x529696a5a6939562967196b8862161a59873957382738173769263528741a62192a0a940974061a592a390a3a273527381732173a65363524031327087a38493a9835273a073a37153714371973170313270)) = box27686_24_gram690_run0 := by decide +kernel

private def box27686_24_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram690_run0.bind (run row27686Orientation.signs 9 0x529696a5a6939562967196b8862161a59873))).map Grid.toRows)
private def box27686_24_gram690_run32 : Option (Grid 12) := box27686_24_gram690_run32Rows.map Grid.ofRows
private theorem box27686_24_gram690_run32_eq : (box27686_24_gram690_run0.bind (run row27686Orientation.signs 9 0x529696a5a6939562967196b8862161a59873)) = box27686_24_gram690_run32 := by decide +kernel

private theorem box27686_24_gram690_run : box27686_24_gram686_right.bind (run row27686Orientation.signs 41 0x529696a5a6939562967196b8862161a59873957382738173769263528741a62192a0a940974061a592a390a3a273527381732173a65363524031327087a38493a9835273a073a37153714371973170313270) = box27686_24_gram690_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x529696a5a6939562967196b8862161a59873957382738173769263528741a62192a0a940974061a592a390a3a273527381732173a65363524031327087a38493a9835273a073a37153714371973170313270 box27686_24_gram690_run0_eq (box27686_24_gram690_run32_eq)

def box27686_24_gram690 : Tree 12 := .close 41 0x529696a5a6939562967196b8862161a59873957382738173769263528741a62192a0a940974061a592a390a3a273527381732173a65363524031327087a38493a9835273a073a37153714371973170313270
private theorem box27686_24_gram690_checked : box27686_24_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram686_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram690_run (by decide +kernel)

def box27686_24_gram686 : Tree 12 := .split 15 0x98406320849360528471a341984084a787a35273807387a175a1a471a371 3 7 (1530655426605) box27686_24_gram687 box27686_24_gram690
private theorem box27686_24_gram686_checked : box27686_24_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram684_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram686_run box27686_24_gram686_left_eq box27686_24_gram686_right_eq box27686_24_gram687_checked box27686_24_gram690_checked

def box27686_24_gram684 : Tree 12 := .split 35 0x849398408493984084939840849398408493984084935031984080915371a940914075a3849384738073537198314031327087a375a3a073914375a1a471a371637143717031 1 10 (128860601135484) box27686_24_gram685 box27686_24_gram686
private theorem box27686_24_gram684_checked : box27686_24_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram683_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram684_run box27686_24_gram684_left_eq box27686_24_gram684_right_eq box27686_24_gram685_checked box27686_24_gram686_checked

private def box27686_24_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram683_right.bind (run row27686Orientation.signs 7 0x6372321021734031327043717031))).map Grid.toRows)
private def box27686_24_gram691_run0 : Option (Grid 12) := box27686_24_gram691_run0Rows.map Grid.ofRows
private theorem box27686_24_gram691_run0_eq : (box27686_24_gram683_right.bind (run row27686Orientation.signs 7 0x6372321021734031327043717031)) = box27686_24_gram691_run0 := by decide +kernel

private theorem box27686_24_gram691_run : box27686_24_gram683_right.bind (run row27686Orientation.signs 7 0x6372321021734031327043717031) = box27686_24_gram691_run0 :=
  box27686_24_gram691_run0_eq

private def box27686_24_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram691_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram691_left : Option (Grid 12) := box27686_24_gram691_leftRows.map Grid.ofRows
private theorem box27686_24_gram691_left_eq : splitChild? row27686Orientation.signs box27686_24_gram691_run0 0 0 1 10 (128860601135484) false = box27686_24_gram691_left := by decide +kernel

private def box27686_24_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram691_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram691_right : Option (Grid 12) := box27686_24_gram691_rightRows.map Grid.ofRows
private theorem box27686_24_gram691_right_eq : splitChild? row27686Orientation.signs box27686_24_gram691_run0 0 0 1 10 (128860601135484) true = box27686_24_gram691_right := by decide +kernel

private def box27686_24_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram691_left.bind (run row27686Orientation.signs 32 0x217332105273217332102173321021739840321021738073635287a132108173217387a1321052738173217387a1321081732173a94032102173847154715371321084a787a32173a07387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram692_run0 : Option (Grid 12) := box27686_24_gram692_run0Rows.map Grid.ofRows
private theorem box27686_24_gram692_run0_eq : (box27686_24_gram691_left.bind (run row27686Orientation.signs 32 0x217332105273217332102173321021739840321021738073635287a132108173217387a1321052738173217387a1321081732173a94032102173847154715371321084a787a32173a07387a175a1a471a371)) = box27686_24_gram692_run0 := by decide +kernel

private def box27686_24_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram692_run0.bind (run row27686Orientation.signs 9 0x217332105273217332102173321021739840))).map Grid.toRows)
private def box27686_24_gram692_run32 : Option (Grid 12) := box27686_24_gram692_run32Rows.map Grid.ofRows
private theorem box27686_24_gram692_run32_eq : (box27686_24_gram692_run0.bind (run row27686Orientation.signs 9 0x217332105273217332102173321021739840)) = box27686_24_gram692_run32 := by decide +kernel

private theorem box27686_24_gram692_run : box27686_24_gram691_left.bind (run row27686Orientation.signs 41 0x217332105273217332102173321021739840321021738073635287a132108173217387a1321052738173217387a1321081732173a94032102173847154715371321084a787a32173a07387a175a1a471a371) = box27686_24_gram692_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x217332105273217332102173321021739840321021738073635287a132108173217387a1321052738173217387a1321081732173a94032102173847154715371321084a787a32173a07387a175a1a471a371 box27686_24_gram692_run0_eq (box27686_24_gram692_run32_eq)

private def box27686_24_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram692_run32 0 0 3 7 (1530655426605) false).map Grid.toRows)
private def box27686_24_gram692_left : Option (Grid 12) := box27686_24_gram692_leftRows.map Grid.ofRows
private theorem box27686_24_gram692_left_eq : splitChild? row27686Orientation.signs box27686_24_gram692_run32 0 0 3 7 (1530655426605) false = box27686_24_gram692_left := by decide +kernel

private def box27686_24_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram692_run32 0 0 3 7 (1530655426605) true).map Grid.toRows)
private def box27686_24_gram692_right : Option (Grid 12) := box27686_24_gram692_rightRows.map Grid.ofRows
private theorem box27686_24_gram692_right_eq : splitChild? row27686Orientation.signs box27686_24_gram692_run32 0 0 3 7 (1530655426605) true = box27686_24_gram692_right := by decide +kernel

private def box27686_24_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram692_left.bind (run row27686Orientation.signs 32 0x63a996b898b696a5a675a693956263527632967163718621a94098409540321096b861a592a397839873a273827352738173217380735073a65376536352763287a1847154716371537180419731503140318621a9409840321061a587a375a382a390a38493a983a2738273527381732173a073a65391436352a3715371437170313210))).map Grid.toRows)
private def box27686_24_gram693_run0 : Option (Grid 12) := box27686_24_gram693_run0Rows.map Grid.ofRows
private theorem box27686_24_gram693_run0_eq : (box27686_24_gram692_left.bind (run row27686Orientation.signs 32 0x63a996b898b696a5a675a693956263527632967163718621a94098409540321096b861a592a397839873a273827352738173217380735073a65376536352763287a1847154716371537180419731503140318621a9409840321061a587a375a382a390a38493a983a2738273527381732173a073a65391436352a3715371437170313210)) = box27686_24_gram693_run0 := by decide +kernel

private def box27686_24_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram693_run0.bind (run row27686Orientation.signs 32 0x63a996b898b696a5a675a693956263527632967163718621a94098409540321096b861a592a397839873a273827352738173217380735073a65376536352763287a18471))).map Grid.toRows)
private def box27686_24_gram693_run32 : Option (Grid 12) := box27686_24_gram693_run32Rows.map Grid.ofRows
private theorem box27686_24_gram693_run32_eq : (box27686_24_gram693_run0.bind (run row27686Orientation.signs 32 0x63a996b898b696a5a675a693956263527632967163718621a94098409540321096b861a592a397839873a273827352738173217380735073a65376536352763287a18471)) = box27686_24_gram693_run32 := by decide +kernel

private def box27686_24_gram693_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram693_run32.bind (run row27686Orientation.signs 2 0x63a996b8))).map Grid.toRows)
private def box27686_24_gram693_run64 : Option (Grid 12) := box27686_24_gram693_run64Rows.map Grid.ofRows
private theorem box27686_24_gram693_run64_eq : (box27686_24_gram693_run32.bind (run row27686Orientation.signs 2 0x63a996b8)) = box27686_24_gram693_run64 := by decide +kernel

private theorem box27686_24_gram693_run : box27686_24_gram692_left.bind (run row27686Orientation.signs 66 0x63a996b898b696a5a675a693956263527632967163718621a94098409540321096b861a592a397839873a273827352738173217380735073a65376536352763287a1847154716371537180419731503140318621a9409840321061a587a375a382a390a38493a983a2738273527381732173a073a65391436352a3715371437170313210) = box27686_24_gram693_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x63a996b898b696a5a675a693956263527632967163718621a94098409540321096b861a592a397839873a273827352738173217380735073a65376536352763287a1847154716371537180419731503140318621a9409840321061a587a375a382a390a38493a983a2738273527381732173a073a65391436352a3715371437170313210 box27686_24_gram693_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x63a996b898b696a5a675a693956263527632967163718621a94098409540321096b861a592a397839873a273827352738173217380735073a65376536352763287a18471 box27686_24_gram693_run32_eq (box27686_24_gram693_run64_eq))

def box27686_24_gram693 : Tree 12 := .close 66 0x63a996b898b696a5a675a693956263527632967163718621a94098409540321096b861a592a397839873a273827352738173217380735073a65376536352763287a1847154716371537180419731503140318621a9409840321061a587a375a382a390a38493a983a2738273527381732173a073a65391436352a3715371437170313210
private theorem box27686_24_gram693_checked : box27686_24_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram692_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram693_run (by decide +kernel)

private def box27686_24_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram692_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a27352739562635296716371a94096b897839873973140318621321061a587a392a382a390a3a983a2738273527381732173a073a6537653954391437632a371437170313210))).map Grid.toRows)
private def box27686_24_gram694_run0 : Option (Grid 12) := box27686_24_gram694_run0Rows.map Grid.ofRows
private theorem box27686_24_gram694_run0_eq : (box27686_24_gram692_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a27352739562635296716371a94096b897839873973140318621321061a587a392a382a390a3a983a2738273527381732173a073a6537653954391437632a371437170313210)) = box27686_24_gram694_run0 := by decide +kernel

private def box27686_24_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram694_run0.bind (run row27686Orientation.signs 8 0x529696a5a67592a3a693a27352739562))).map Grid.toRows)
private def box27686_24_gram694_run32 : Option (Grid 12) := box27686_24_gram694_run32Rows.map Grid.ofRows
private theorem box27686_24_gram694_run32_eq : (box27686_24_gram694_run0.bind (run row27686Orientation.signs 8 0x529696a5a67592a3a693a27352739562)) = box27686_24_gram694_run32 := by decide +kernel

private theorem box27686_24_gram694_run : box27686_24_gram692_right.bind (run row27686Orientation.signs 40 0x529696a5a67592a3a693a27352739562635296716371a94096b897839873973140318621321061a587a392a382a390a3a983a2738273527381732173a073a6537653954391437632a371437170313210) = box27686_24_gram694_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x529696a5a67592a3a693a27352739562635296716371a94096b897839873973140318621321061a587a392a382a390a3a983a2738273527381732173a073a6537653954391437632a371437170313210 box27686_24_gram694_run0_eq (box27686_24_gram694_run32_eq)

def box27686_24_gram694 : Tree 12 := .close 40 0x529696a5a67592a3a693a27352739562635296716371a94096b897839873973140318621321061a587a392a382a390a3a983a2738273527381732173a073a6537653954391437632a371437170313210
private theorem box27686_24_gram694_checked : box27686_24_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram692_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram694_run (by decide +kernel)

def box27686_24_gram692 : Tree 12 := .split 41 0x217332105273217332102173321021739840321021738073635287a132108173217387a1321052738173217387a1321081732173a94032102173847154715371321084a787a32173a07387a175a1a471a371 3 7 (1530655426605) box27686_24_gram693 box27686_24_gram694
private theorem box27686_24_gram692_checked : box27686_24_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram691_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram692_run box27686_24_gram692_left_eq box27686_24_gram692_right_eq box27686_24_gram693_checked box27686_24_gram694_checked

private def box27686_24_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram691_right.bind (run row27686Orientation.signs 16 0x63523210527321735371321075a32173321084a787a3217387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram695_run0 : Option (Grid 12) := box27686_24_gram695_run0Rows.map Grid.ofRows
private theorem box27686_24_gram695_run0_eq : (box27686_24_gram691_right.bind (run row27686Orientation.signs 16 0x63523210527321735371321075a32173321084a787a3217387a175a1a471a371)) = box27686_24_gram695_run0 := by decide +kernel

private theorem box27686_24_gram695_run : box27686_24_gram691_right.bind (run row27686Orientation.signs 16 0x63523210527321735371321075a32173321084a787a3217387a175a1a471a371) = box27686_24_gram695_run0 :=
  box27686_24_gram695_run0_eq

private def box27686_24_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram695_run0 0 0 3 7 (1530655426605) false).map Grid.toRows)
private def box27686_24_gram695_left : Option (Grid 12) := box27686_24_gram695_leftRows.map Grid.ofRows
private theorem box27686_24_gram695_left_eq : splitChild? row27686Orientation.signs box27686_24_gram695_run0 0 0 3 7 (1530655426605) false = box27686_24_gram695_left := by decide +kernel

private def box27686_24_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram695_run0 0 0 3 7 (1530655426605) true).map Grid.toRows)
private def box27686_24_gram695_right : Option (Grid 12) := box27686_24_gram695_rightRows.map Grid.ofRows
private theorem box27686_24_gram695_right_eq : splitChild? row27686Orientation.signs box27686_24_gram695_run0 0 0 3 7 (1530655426605) true = box27686_24_gram695_right := by decide +kernel

private def box27686_24_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram695_left.bind (run row27686Orientation.signs 22 0xa940984061a58493a27321738073a6537653635284719840321087a375a352732173a0738073a37153717031))).map Grid.toRows)
private def box27686_24_gram696_run0 : Option (Grid 12) := box27686_24_gram696_run0Rows.map Grid.ofRows
private theorem box27686_24_gram696_run0_eq : (box27686_24_gram695_left.bind (run row27686Orientation.signs 22 0xa940984061a58493a27321738073a6537653635284719840321087a375a352732173a0738073a37153717031)) = box27686_24_gram696_run0 := by decide +kernel

private theorem box27686_24_gram696_run : box27686_24_gram695_left.bind (run row27686Orientation.signs 22 0xa940984061a58493a27321738073a6537653635284719840321087a375a352732173a0738073a37153717031) = box27686_24_gram696_run0 :=
  box27686_24_gram696_run0_eq

private def box27686_24_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram696_run0 0 0 1 7 (-77724381309972) false).map Grid.toRows)
private def box27686_24_gram696_left : Option (Grid 12) := box27686_24_gram696_leftRows.map Grid.ofRows
private theorem box27686_24_gram696_left_eq : splitChild? row27686Orientation.signs box27686_24_gram696_run0 0 0 1 7 (-77724381309972) false = box27686_24_gram696_left := by decide +kernel

private def box27686_24_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram696_run0 0 0 1 7 (-77724381309972) true).map Grid.toRows)
private def box27686_24_gram696_right : Option (Grid 12) := box27686_24_gram696_rightRows.map Grid.ofRows
private theorem box27686_24_gram696_right_eq : splitChild? row27686Orientation.signs box27686_24_gram696_run0 0 0 1 7 (-77724381309972) true = box27686_24_gram696_right := by decide +kernel

private def box27686_24_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram696_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693527395439562635296715471637153719731a62192a0a940321075a392a390a3a983a27352732173a073914375a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_24_gram697_run0 : Option (Grid 12) := box27686_24_gram697_run0Rows.map Grid.ofRows
private theorem box27686_24_gram697_run0_eq : (box27686_24_gram696_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693527395439562635296715471637153719731a62192a0a940321075a392a390a3a983a27352732173a073914375a1a471a3715371437170313210)) = box27686_24_gram697_run0 := by decide +kernel

private def box27686_24_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram697_run0.bind (run row27686Orientation.signs 1 0x5296))).map Grid.toRows)
private def box27686_24_gram697_run32 : Option (Grid 12) := box27686_24_gram697_run32Rows.map Grid.ofRows
private theorem box27686_24_gram697_run32_eq : (box27686_24_gram697_run0.bind (run row27686Orientation.signs 1 0x5296)) = box27686_24_gram697_run32 := by decide +kernel

private theorem box27686_24_gram697_run : box27686_24_gram696_left.bind (run row27686Orientation.signs 33 0x529696a592a3a693527395439562635296715471637153719731a62192a0a940321075a392a390a3a983a27352732173a073914375a1a471a3715371437170313210) = box27686_24_gram697_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x529696a592a3a693527395439562635296715471637153719731a62192a0a940321075a392a390a3a983a27352732173a073914375a1a471a3715371437170313210 box27686_24_gram697_run0_eq (box27686_24_gram697_run32_eq)

def box27686_24_gram697 : Tree 12 := .close 33 0x529696a592a3a693527395439562635296715471637153719731a62192a0a940321075a392a390a3a983a27352732173a073914375a1a471a3715371437170313210
private theorem box27686_24_gram697_checked : box27686_24_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram696_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram697_run (by decide +kernel)

private def box27686_24_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram696_right.bind (run row27686Orientation.signs 32 0x529696a592a3a69352739543956296526352967154715371974197317621a940321061a5957497a375a392a390a3a983a27352732173a0739543914375a1a4715471a371537143717031a6213210))).map Grid.toRows)
private def box27686_24_gram698_run0 : Option (Grid 12) := box27686_24_gram698_run0Rows.map Grid.ofRows
private theorem box27686_24_gram698_run0_eq : (box27686_24_gram696_right.bind (run row27686Orientation.signs 32 0x529696a592a3a69352739543956296526352967154715371974197317621a940321061a5957497a375a392a390a3a983a27352732173a0739543914375a1a4715471a371537143717031a6213210)) = box27686_24_gram698_run0 := by decide +kernel

private def box27686_24_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram698_run0.bind (run row27686Orientation.signs 7 0x529696a592a3a693527395439562))).map Grid.toRows)
private def box27686_24_gram698_run32 : Option (Grid 12) := box27686_24_gram698_run32Rows.map Grid.ofRows
private theorem box27686_24_gram698_run32_eq : (box27686_24_gram698_run0.bind (run row27686Orientation.signs 7 0x529696a592a3a693527395439562)) = box27686_24_gram698_run32 := by decide +kernel

private theorem box27686_24_gram698_run : box27686_24_gram696_right.bind (run row27686Orientation.signs 39 0x529696a592a3a69352739543956296526352967154715371974197317621a940321061a5957497a375a392a390a3a983a27352732173a0739543914375a1a4715471a371537143717031a6213210) = box27686_24_gram698_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x529696a592a3a69352739543956296526352967154715371974197317621a940321061a5957497a375a392a390a3a983a27352732173a0739543914375a1a4715471a371537143717031a6213210 box27686_24_gram698_run0_eq (box27686_24_gram698_run32_eq)

def box27686_24_gram698 : Tree 12 := .close 39 0x529696a592a3a69352739543956296526352967154715371974197317621a940321061a5957497a375a392a390a3a983a27352732173a0739543914375a1a4715471a371537143717031a6213210
private theorem box27686_24_gram698_checked : box27686_24_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram696_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram698_run (by decide +kernel)

def box27686_24_gram696 : Tree 12 := .split 22 0xa940984061a58493a27321738073a6537653635284719840321087a375a352732173a0738073a37153717031 1 7 (-77724381309972) box27686_24_gram697 box27686_24_gram698
private theorem box27686_24_gram696_checked : box27686_24_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram695_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram696_run box27686_24_gram696_left_eq box27686_24_gram696_right_eq box27686_24_gram697_checked box27686_24_gram698_checked

private def box27686_24_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram695_right.bind (run row27686Orientation.signs 32 0x86b961a5827321739671a6217621321061a52173763282a1a621321061a5a2732173a621321061a521736352a62132102173321052732173984097409140321090a38493a983a273817321739840321061a590a38493a983217380738471537197314031a9409840321087a375a32173a0738073a65376539143a37143717031))).map Grid.toRows)
private def box27686_24_gram699_run0 : Option (Grid 12) := box27686_24_gram699_run0Rows.map Grid.ofRows
private theorem box27686_24_gram699_run0_eq : (box27686_24_gram695_right.bind (run row27686Orientation.signs 32 0x86b961a5827321739671a6217621321061a52173763282a1a621321061a5a2732173a621321061a521736352a62132102173321052732173984097409140321090a38493a983a273817321739840321061a590a38493a983217380738471537197314031a9409840321087a375a32173a0738073a65376539143a37143717031)) = box27686_24_gram699_run0 := by decide +kernel

private def box27686_24_gram699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram699_run0.bind (run row27686Orientation.signs 32 0x86b961a5827321739671a6217621321061a52173763282a1a621321061a5a2732173a621321061a521736352a621321021733210527321739840974091403210))).map Grid.toRows)
private def box27686_24_gram699_run32 : Option (Grid 12) := box27686_24_gram699_run32Rows.map Grid.ofRows
private theorem box27686_24_gram699_run32_eq : (box27686_24_gram699_run0.bind (run row27686Orientation.signs 32 0x86b961a5827321739671a6217621321061a52173763282a1a621321061a5a2732173a621321061a521736352a621321021733210527321739840974091403210)) = box27686_24_gram699_run32 := by decide +kernel

private theorem box27686_24_gram699_run : box27686_24_gram695_right.bind (run row27686Orientation.signs 64 0x86b961a5827321739671a6217621321061a52173763282a1a621321061a5a2732173a621321061a521736352a62132102173321052732173984097409140321090a38493a983a273817321739840321061a590a38493a983217380738471537197314031a9409840321087a375a32173a0738073a65376539143a37143717031) = box27686_24_gram699_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x86b961a5827321739671a6217621321061a52173763282a1a621321061a5a2732173a621321061a521736352a62132102173321052732173984097409140321090a38493a983a273817321739840321061a590a38493a983217380738471537197314031a9409840321087a375a32173a0738073a65376539143a37143717031 box27686_24_gram699_run0_eq (box27686_24_gram699_run32_eq)

private def box27686_24_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram699_run32 0 0 1 7 (-77724381309972) false).map Grid.toRows)
private def box27686_24_gram699_left : Option (Grid 12) := box27686_24_gram699_leftRows.map Grid.ofRows
private theorem box27686_24_gram699_left_eq : splitChild? row27686Orientation.signs box27686_24_gram699_run32 0 0 1 7 (-77724381309972) false = box27686_24_gram699_left := by decide +kernel

private def box27686_24_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram699_run32 0 0 1 7 (-77724381309972) true).map Grid.toRows)
private def box27686_24_gram699_right : Option (Grid 12) := box27686_24_gram699_rightRows.map Grid.ofRows
private theorem box27686_24_gram699_right_eq : splitChild? row27686Orientation.signs box27686_24_gram699_run32 0 0 1 7 (-77724381309972) true = box27686_24_gram699_right := by decide +kernel

private def box27686_24_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram699_left.bind (run row27686Orientation.signs 32 0x9265957497539562967154715371762192a0a9409740914096b898b697a375a392a390a3a9839873a27352732173a073914375a19671a471a371537143719741973170318621))).map Grid.toRows)
private def box27686_24_gram700_run0 : Option (Grid 12) := box27686_24_gram700_run0Rows.map Grid.ofRows
private theorem box27686_24_gram700_run0_eq : (box27686_24_gram699_left.bind (run row27686Orientation.signs 32 0x9265957497539562967154715371762192a0a9409740914096b898b697a375a392a390a3a9839873a27352732173a073914375a19671a471a371537143719741973170318621)) = box27686_24_gram700_run0 := by decide +kernel

private def box27686_24_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram700_run0.bind (run row27686Orientation.signs 3 0x926595749753))).map Grid.toRows)
private def box27686_24_gram700_run32 : Option (Grid 12) := box27686_24_gram700_run32Rows.map Grid.ofRows
private theorem box27686_24_gram700_run32_eq : (box27686_24_gram700_run0.bind (run row27686Orientation.signs 3 0x926595749753)) = box27686_24_gram700_run32 := by decide +kernel

private theorem box27686_24_gram700_run : box27686_24_gram699_left.bind (run row27686Orientation.signs 35 0x9265957497539562967154715371762192a0a9409740914096b898b697a375a392a390a3a9839873a27352732173a073914375a19671a471a371537143719741973170318621) = box27686_24_gram700_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x9265957497539562967154715371762192a0a9409740914096b898b697a375a392a390a3a9839873a27352732173a073914375a19671a471a371537143719741973170318621 box27686_24_gram700_run0_eq (box27686_24_gram700_run32_eq)

def box27686_24_gram700 : Tree 12 := .close 35 0x9265957497539562967154715371762192a0a9409740914096b898b697a375a392a390a3a9839873a27352732173a073914375a19671a471a371537143719741973170318621
private theorem box27686_24_gram700_checked : box27686_24_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram699_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram700_run (by decide +kernel)

private def box27686_24_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram699_right.bind (run row27686Orientation.signs 32 0xa965957475a3a693a9839753956263529671547153719731a621762192a03270a9409740914096b898b675a390a3a9839873a27352732173a073914375a19671a471a371537143719731703186217621))).map Grid.toRows)
private def box27686_24_gram701_run0 : Option (Grid 12) := box27686_24_gram701_run0Rows.map Grid.ofRows
private theorem box27686_24_gram701_run0_eq : (box27686_24_gram699_right.bind (run row27686Orientation.signs 32 0xa965957475a3a693a9839753956263529671547153719731a621762192a03270a9409740914096b898b675a390a3a9839873a27352732173a073914375a19671a471a371537143719731703186217621)) = box27686_24_gram701_run0 := by decide +kernel

private def box27686_24_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram701_run0.bind (run row27686Orientation.signs 8 0xa965957475a3a693a983975395626352))).map Grid.toRows)
private def box27686_24_gram701_run32 : Option (Grid 12) := box27686_24_gram701_run32Rows.map Grid.ofRows
private theorem box27686_24_gram701_run32_eq : (box27686_24_gram701_run0.bind (run row27686Orientation.signs 8 0xa965957475a3a693a983975395626352)) = box27686_24_gram701_run32 := by decide +kernel

private theorem box27686_24_gram701_run : box27686_24_gram699_right.bind (run row27686Orientation.signs 40 0xa965957475a3a693a9839753956263529671547153719731a621762192a03270a9409740914096b898b675a390a3a9839873a27352732173a073914375a19671a471a371537143719731703186217621) = box27686_24_gram701_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa965957475a3a693a9839753956263529671547153719731a621762192a03270a9409740914096b898b675a390a3a9839873a27352732173a073914375a19671a471a371537143719731703186217621 box27686_24_gram701_run0_eq (box27686_24_gram701_run32_eq)

def box27686_24_gram701 : Tree 12 := .close 40 0xa965957475a3a693a9839753956263529671547153719731a621762192a03270a9409740914096b898b675a390a3a9839873a27352732173a073914375a19671a471a371537143719731703186217621
private theorem box27686_24_gram701_checked : box27686_24_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram699_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram701_run (by decide +kernel)

def box27686_24_gram699 : Tree 12 := .split 64 0x86b961a5827321739671a6217621321061a52173763282a1a621321061a5a2732173a621321061a521736352a62132102173321052732173984097409140321090a38493a983a273817321739840321061a590a38493a983217380738471537197314031a9409840321087a375a32173a0738073a65376539143a37143717031 1 7 (-77724381309972) box27686_24_gram700 box27686_24_gram701
private theorem box27686_24_gram699_checked : box27686_24_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram695_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram699_run box27686_24_gram699_left_eq box27686_24_gram699_right_eq box27686_24_gram700_checked box27686_24_gram701_checked

def box27686_24_gram695 : Tree 12 := .split 16 0x63523210527321735371321075a32173321084a787a3217387a175a1a471a371 3 7 (1530655426605) box27686_24_gram696 box27686_24_gram699
private theorem box27686_24_gram695_checked : box27686_24_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram691_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram695_run box27686_24_gram695_left_eq box27686_24_gram695_right_eq box27686_24_gram696_checked box27686_24_gram699_checked

def box27686_24_gram691 : Tree 12 := .split 7 0x6372321021734031327043717031 1 10 (128860601135484) box27686_24_gram692 box27686_24_gram695
private theorem box27686_24_gram691_checked : box27686_24_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram683_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram691_run box27686_24_gram691_left_eq box27686_24_gram691_right_eq box27686_24_gram692_checked box27686_24_gram695_checked

def box27686_24_gram683 : Tree 12 := .split 0 0x0 1 7 (-83406183512807) box27686_24_gram684 box27686_24_gram691
theorem box27686_24_gram683_checked : box27686_24_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram682_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram683_run box27686_24_gram683_left_eq box27686_24_gram683_right_eq box27686_24_gram684_checked box27686_24_gram691_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
