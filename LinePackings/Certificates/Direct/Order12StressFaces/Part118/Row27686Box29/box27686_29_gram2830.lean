module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2806_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_29_gram2830_run0 : Option (Grid 12) := box27686_29_gram2830_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2830_run0_eq : (box27686_29_gram2806_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_29_gram2830_run0 := by decide +kernel

private theorem box27686_29_gram2830_run : box27686_29_gram2806_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_29_gram2830_run0 :=
  box27686_29_gram2830_run0_eq

private def box27686_29_gram2830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2830_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2830_left : Option (Grid 12) := box27686_29_gram2830_leftRows.map Grid.ofRows
private theorem box27686_29_gram2830_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2830_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2830_left := by decide +kernel

private def box27686_29_gram2830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2830_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2830_right : Option (Grid 12) := box27686_29_gram2830_rightRows.map Grid.ofRows
private theorem box27686_29_gram2830_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2830_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2830_right := by decide +kernel

private def box27686_29_gram2831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2830_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_29_gram2831_run0 : Option (Grid 12) := box27686_29_gram2831_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2831_run0_eq : (box27686_29_gram2830_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_29_gram2831_run0 := by decide +kernel

private theorem box27686_29_gram2831_run : box27686_29_gram2830_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_29_gram2831_run0 :=
  box27686_29_gram2831_run0_eq

private def box27686_29_gram2831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2831_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2831_left : Option (Grid 12) := box27686_29_gram2831_leftRows.map Grid.ofRows
private theorem box27686_29_gram2831_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2831_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2831_left := by decide +kernel

private def box27686_29_gram2831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2831_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2831_right : Option (Grid 12) := box27686_29_gram2831_rightRows.map Grid.ofRows
private theorem box27686_29_gram2831_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2831_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2831_right := by decide +kernel

private def box27686_29_gram2832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2831_left.bind (run row27686Orientation.signs 5 0x43a7507375a1a471a371))).map Grid.toRows)
private def box27686_29_gram2832_run0 : Option (Grid 12) := box27686_29_gram2832_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2832_run0_eq : (box27686_29_gram2831_left.bind (run row27686Orientation.signs 5 0x43a7507375a1a471a371)) = box27686_29_gram2832_run0 := by decide +kernel

private theorem box27686_29_gram2832_run : box27686_29_gram2831_left.bind (run row27686Orientation.signs 5 0x43a7507375a1a471a371) = box27686_29_gram2832_run0 :=
  box27686_29_gram2832_run0_eq

private def box27686_29_gram2832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2832_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram2832_left : Option (Grid 12) := box27686_29_gram2832_leftRows.map Grid.ofRows
private theorem box27686_29_gram2832_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2832_run0 0 0 3 7 (85988642750899) false = box27686_29_gram2832_left := by decide +kernel

private def box27686_29_gram2832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2832_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram2832_right : Option (Grid 12) := box27686_29_gram2832_rightRows.map Grid.ofRows
private theorem box27686_29_gram2832_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2832_run0 0 0 3 7 (85988642750899) true = box27686_29_gram2832_right := by decide +kernel

private def box27686_29_gram2833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2832_left.bind (run row27686Orientation.signs 8 0x2173637250313270a072537143717031))).map Grid.toRows)
private def box27686_29_gram2833_run0 : Option (Grid 12) := box27686_29_gram2833_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2833_run0_eq : (box27686_29_gram2832_left.bind (run row27686Orientation.signs 8 0x2173637250313270a072537143717031)) = box27686_29_gram2833_run0 := by decide +kernel

private theorem box27686_29_gram2833_run : box27686_29_gram2832_left.bind (run row27686Orientation.signs 8 0x2173637250313270a072537143717031) = box27686_29_gram2833_run0 :=
  box27686_29_gram2833_run0_eq

private def box27686_29_gram2833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2833_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2833_left : Option (Grid 12) := box27686_29_gram2833_leftRows.map Grid.ofRows
private theorem box27686_29_gram2833_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2833_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2833_left := by decide +kernel

private def box27686_29_gram2833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2833_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2833_right : Option (Grid 12) := box27686_29_gram2833_rightRows.map Grid.ofRows
private theorem box27686_29_gram2833_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2833_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2833_right := by decide +kernel

private def box27686_29_gram2834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2833_left.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b898b661759671862176219840617582732173975395419731762184a0327061a584938173a0738073a65376539143635253717051403143a787a3527387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2834_run0 : Option (Grid 12) := box27686_29_gram2834_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2834_run0_eq : (box27686_29_gram2833_left.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b898b661759671862176219840617582732173975395419731762184a0327061a584938173a0738073a65376539143635253717051403143a787a3527387a175a154a182a1a471a371)) = box27686_29_gram2834_run0 := by decide +kernel

private def box27686_29_gram2834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2834_run0.bind (run row27686Orientation.signs 14 0x6082807260727681608186718261762186b996b898b6617596718621))).map Grid.toRows)
private def box27686_29_gram2834_run32 : Option (Grid 12) := box27686_29_gram2834_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2834_run32_eq : (box27686_29_gram2834_run0.bind (run row27686Orientation.signs 14 0x6082807260727681608186718261762186b996b898b6617596718621)) = box27686_29_gram2834_run32 := by decide +kernel

private theorem box27686_29_gram2834_run : box27686_29_gram2833_left.bind (run row27686Orientation.signs 46 0x6082807260727681608186718261762186b996b898b661759671862176219840617582732173975395419731762184a0327061a584938173a0738073a65376539143635253717051403143a787a3527387a175a154a182a1a471a371) = box27686_29_gram2834_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x6082807260727681608186718261762186b996b898b661759671862176219840617582732173975395419731762184a0327061a584938173a0738073a65376539143635253717051403143a787a3527387a175a154a182a1a471a371 box27686_29_gram2834_run0_eq (box27686_29_gram2834_run32_eq)

def box27686_29_gram2834 : Tree 12 := .close 46 0x6082807260727681608186718261762186b996b898b661759671862176219840617582732173975395419731762184a0327061a584938173a0738073a65376539143635253717051403143a787a3527387a175a154a182a1a471a371
private theorem box27686_29_gram2834_checked : box27686_29_gram2834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2833_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2834_run (by decide +kernel)

private def box27686_29_gram2835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2833_right.bind (run row27686Orientation.signs 32 0x98b698a3a983a382826132a021a0984086b996b821a798b66175a273817387a196718621762184a032a021a0a940984082a76175a273827381738073975387a1a05195415031762184a03270974021a761a58493a2738173a0738073a65376539143635253717051403143a732a787a3527387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram2835_run0 : Option (Grid 12) := box27686_29_gram2835_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2835_run0_eq : (box27686_29_gram2833_right.bind (run row27686Orientation.signs 32 0x98b698a3a983a382826132a021a0984086b996b821a798b66175a273817387a196718621762184a032a021a0a940984082a76175a273827381738073975387a1a05195415031762184a03270974021a761a58493a2738173a0738073a65376539143635253717051403143a732a787a3527387a175a154a150a1a471a371)) = box27686_29_gram2835_run0 := by decide +kernel

private def box27686_29_gram2835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2835_run0.bind (run row27686Orientation.signs 31 0x98b698a3a983a382826132a021a0984086b996b821a798b66175a273817387a196718621762184a032a021a0a940984082a76175a2738273817380739753))).map Grid.toRows)
private def box27686_29_gram2835_run32 : Option (Grid 12) := box27686_29_gram2835_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2835_run32_eq : (box27686_29_gram2835_run0.bind (run row27686Orientation.signs 31 0x98b698a3a983a382826132a021a0984086b996b821a798b66175a273817387a196718621762184a032a021a0a940984082a76175a2738273817380739753)) = box27686_29_gram2835_run32 := by decide +kernel

private theorem box27686_29_gram2835_run : box27686_29_gram2833_right.bind (run row27686Orientation.signs 63 0x98b698a3a983a382826132a021a0984086b996b821a798b66175a273817387a196718621762184a032a021a0a940984082a76175a273827381738073975387a1a05195415031762184a03270974021a761a58493a2738173a0738073a65376539143635253717051403143a732a787a3527387a175a154a150a1a471a371) = box27686_29_gram2835_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x98b698a3a983a382826132a021a0984086b996b821a798b66175a273817387a196718621762184a032a021a0a940984082a76175a273827381738073975387a1a05195415031762184a03270974021a761a58493a2738173a0738073a65376539143635253717051403143a732a787a3527387a175a154a150a1a471a371 box27686_29_gram2835_run0_eq (box27686_29_gram2835_run32_eq)

def box27686_29_gram2835 : Tree 12 := .close 63 0x98b698a3a983a382826132a021a0984086b996b821a798b66175a273817387a196718621762184a032a021a0a940984082a76175a273827381738073975387a1a05195415031762184a03270974021a761a58493a2738173a0738073a65376539143635253717051403143a732a787a3527387a175a154a150a1a471a371
private theorem box27686_29_gram2835_checked : box27686_29_gram2835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2833_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2835_run (by decide +kernel)

def box27686_29_gram2833 : Tree 12 := .split 8 0x2173637250313270a072537143717031 1 10 (124953344986881) box27686_29_gram2834 box27686_29_gram2835
private theorem box27686_29_gram2833_checked : box27686_29_gram2833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2832_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2833_run box27686_29_gram2833_left_eq box27686_29_gram2833_right_eq box27686_29_gram2834_checked box27686_29_gram2835_checked

private def box27686_29_gram2836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2832_right.bind (run row27686Orientation.signs 11 0x637221737653327032a76372a072a371537143717031))).map Grid.toRows)
private def box27686_29_gram2836_run0 : Option (Grid 12) := box27686_29_gram2836_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2836_run0_eq : (box27686_29_gram2832_right.bind (run row27686Orientation.signs 11 0x637221737653327032a76372a072a371537143717031)) = box27686_29_gram2836_run0 := by decide +kernel

private theorem box27686_29_gram2836_run : box27686_29_gram2832_right.bind (run row27686Orientation.signs 11 0x637221737653327032a76372a072a371537143717031) = box27686_29_gram2836_run0 :=
  box27686_29_gram2836_run0_eq

private def box27686_29_gram2836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2836_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2836_left : Option (Grid 12) := box27686_29_gram2836_leftRows.map Grid.ofRows
private theorem box27686_29_gram2836_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2836_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2836_left := by decide +kernel

private def box27686_29_gram2836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2836_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2836_right : Option (Grid 12) := box27686_29_gram2836_rightRows.map Grid.ofRows
private theorem box27686_29_gram2836_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2836_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2836_right := by decide +kernel

private def box27686_29_gram2837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2836_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675617598a395718621762121a0a940984061759753a05195415031762184a0974061a58493827381738073a6537653914363525371403143a787a3a2735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2837_run0 : Option (Grid 12) := box27686_29_gram2837_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2837_run0_eq : (box27686_29_gram2836_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675617598a395718621762121a0a940984061759753a05195415031762184a0974061a58493827381738073a6537653914363525371403143a787a3a2735273a07375a154a1a471a371)) = box27686_29_gram2837_run0 := by decide +kernel

private def box27686_29_gram2837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2837_run0.bind (run row27686Orientation.signs 11 0x81628132826186b996b898b69675617598a395718621))).map Grid.toRows)
private def box27686_29_gram2837_run32 : Option (Grid 12) := box27686_29_gram2837_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2837_run32_eq : (box27686_29_gram2837_run0.bind (run row27686Orientation.signs 11 0x81628132826186b996b898b69675617598a395718621)) = box27686_29_gram2837_run32 := by decide +kernel

private theorem box27686_29_gram2837_run : box27686_29_gram2836_left.bind (run row27686Orientation.signs 43 0x81628132826186b996b898b69675617598a395718621762121a0a940984061759753a05195415031762184a0974061a58493827381738073a6537653914363525371403143a787a3a2735273a07375a154a1a471a371) = box27686_29_gram2837_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x81628132826186b996b898b69675617598a395718621762121a0a940984061759753a05195415031762184a0974061a58493827381738073a6537653914363525371403143a787a3a2735273a07375a154a1a471a371 box27686_29_gram2837_run0_eq (box27686_29_gram2837_run32_eq)

def box27686_29_gram2837 : Tree 12 := .close 43 0x81628132826186b996b898b69675617598a395718621762121a0a940984061759753a05195415031762184a0974061a58493827381738073a6537653914363525371403143a787a3a2735273a07375a154a1a471a371
private theorem box27686_29_gram2837_checked : box27686_29_gram2837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2836_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2837_run (by decide +kernel)

private def box27686_29_gram2838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2836_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175827396718671762198406175817397539541762184a0974021a761a58493a2738073a65376539143635253714031213043a732a787a35273a07375a154a1a371))).map Grid.toRows)
private def box27686_29_gram2838_run0 : Option (Grid 12) := box27686_29_gram2838_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2838_run0_eq : (box27686_29_gram2836_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175827396718671762198406175817397539541762184a0974021a761a58493a2738073a65376539143635253714031213043a732a787a35273a07375a154a1a371)) = box27686_29_gram2838_run0 := by decide +kernel

private def box27686_29_gram2838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2838_run0.bind (run row27686Orientation.signs 5 0x826186b996b898b66175))).map Grid.toRows)
private def box27686_29_gram2838_run32 : Option (Grid 12) := box27686_29_gram2838_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2838_run32_eq : (box27686_29_gram2838_run0.bind (run row27686Orientation.signs 5 0x826186b996b898b66175)) = box27686_29_gram2838_run32 := by decide +kernel

private theorem box27686_29_gram2838_run : box27686_29_gram2836_right.bind (run row27686Orientation.signs 37 0x826186b996b898b66175827396718671762198406175817397539541762184a0974021a761a58493a2738073a65376539143635253714031213043a732a787a35273a07375a154a1a371) = box27686_29_gram2838_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826186b996b898b66175827396718671762198406175817397539541762184a0974021a761a58493a2738073a65376539143635253714031213043a732a787a35273a07375a154a1a371 box27686_29_gram2838_run0_eq (box27686_29_gram2838_run32_eq)

def box27686_29_gram2838 : Tree 12 := .close 37 0x826186b996b898b66175827396718671762198406175817397539541762184a0974021a761a58493a2738073a65376539143635253714031213043a732a787a35273a07375a154a1a371
private theorem box27686_29_gram2838_checked : box27686_29_gram2838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2836_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2838_run (by decide +kernel)

def box27686_29_gram2836 : Tree 12 := .split 11 0x637221737653327032a76372a072a371537143717031 1 10 (124953344986881) box27686_29_gram2837 box27686_29_gram2838
private theorem box27686_29_gram2836_checked : box27686_29_gram2836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2832_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2836_run box27686_29_gram2836_left_eq box27686_29_gram2836_right_eq box27686_29_gram2837_checked box27686_29_gram2838_checked

def box27686_29_gram2832 : Tree 12 := .split 5 0x43a7507375a1a471a371 3 7 (85988642750899) box27686_29_gram2833 box27686_29_gram2836
private theorem box27686_29_gram2832_checked : box27686_29_gram2832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2831_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2832_run box27686_29_gram2832_left_eq box27686_29_gram2832_right_eq box27686_29_gram2833_checked box27686_29_gram2836_checked

private def box27686_29_gram2839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2831_right.bind (run row27686Orientation.signs 12 0x637232a0a2733270a073a07275a1a4715471a37176517031))).map Grid.toRows)
private def box27686_29_gram2839_run0 : Option (Grid 12) := box27686_29_gram2839_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2839_run0_eq : (box27686_29_gram2831_right.bind (run row27686Orientation.signs 12 0x637232a0a2733270a073a07275a1a4715471a37176517031)) = box27686_29_gram2839_run0 := by decide +kernel

private theorem box27686_29_gram2839_run : box27686_29_gram2831_right.bind (run row27686Orientation.signs 12 0x637232a0a2733270a073a07275a1a4715471a37176517031) = box27686_29_gram2839_run0 :=
  box27686_29_gram2839_run0_eq

private def box27686_29_gram2839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2839_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram2839_left : Option (Grid 12) := box27686_29_gram2839_leftRows.map Grid.ofRows
private theorem box27686_29_gram2839_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2839_run0 0 0 3 7 (85988642750899) false = box27686_29_gram2839_left := by decide +kernel

private def box27686_29_gram2839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2839_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram2839_right : Option (Grid 12) := box27686_29_gram2839_rightRows.map Grid.ofRows
private theorem box27686_29_gram2839_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2839_run0 0 0 3 7 (85988642750899) true = box27686_29_gram2839_right := by decide +kernel

private def box27686_29_gram2840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2839_left.bind (run row27686Orientation.signs 32 0x96b8867176216175762161752173762132a021a76175a27398a032a0a27381732173807387a19541762132a0a940974061a5a27381732173a65376539143635287a1403132a043a732a787a35273a073a072a37153717031))).map Grid.toRows)
private def box27686_29_gram2840_run0 : Option (Grid 12) := box27686_29_gram2840_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2840_run0_eq : (box27686_29_gram2839_left.bind (run row27686Orientation.signs 32 0x96b8867176216175762161752173762132a021a76175a27398a032a0a27381732173807387a19541762132a0a940974061a5a27381732173a65376539143635287a1403132a043a732a787a35273a073a072a37153717031)) = box27686_29_gram2840_run0 := by decide +kernel

private def box27686_29_gram2840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2840_run0.bind (run row27686Orientation.signs 12 0x96b8867176216175762161752173762132a021a76175a273))).map Grid.toRows)
private def box27686_29_gram2840_run32 : Option (Grid 12) := box27686_29_gram2840_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2840_run32_eq : (box27686_29_gram2840_run0.bind (run row27686Orientation.signs 12 0x96b8867176216175762161752173762132a021a76175a273)) = box27686_29_gram2840_run32 := by decide +kernel

private theorem box27686_29_gram2840_run : box27686_29_gram2839_left.bind (run row27686Orientation.signs 44 0x96b8867176216175762161752173762132a021a76175a27398a032a0a27381732173807387a19541762132a0a940974061a5a27381732173a65376539143635287a1403132a043a732a787a35273a073a072a37153717031) = box27686_29_gram2840_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x96b8867176216175762161752173762132a021a76175a27398a032a0a27381732173807387a19541762132a0a940974061a5a27381732173a65376539143635287a1403132a043a732a787a35273a073a072a37153717031 box27686_29_gram2840_run0_eq (box27686_29_gram2840_run32_eq)

private def box27686_29_gram2840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2840_run32 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2840_left : Option (Grid 12) := box27686_29_gram2840_leftRows.map Grid.ofRows
private theorem box27686_29_gram2840_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2840_run32 0 0 1 10 (124953344986881) false = box27686_29_gram2840_left := by decide +kernel

private def box27686_29_gram2840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2840_run32 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2840_right : Option (Grid 12) := box27686_29_gram2840_rightRows.map Grid.ofRows
private theorem box27686_29_gram2840_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2840_run32 0 0 1 10 (124953344986881) true = box27686_29_gram2840_right := by decide +kernel

private def box27686_29_gram2841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2840_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675975386719541762198a0a940974086b996b821a798b696756175a273817321738073975391438671537140519541762198a032a0a94096b843a721a798b69675617587a3a2738173a07380735073975387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram2841_run0 : Option (Grid 12) := box27686_29_gram2841_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2841_run0_eq : (box27686_29_gram2840_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675975386719541762198a0a940974086b996b821a798b696756175a273817321738073975391438671537140519541762198a032a0a94096b843a721a798b69675617587a3a2738173a07380735073975387a175a154a150a1a471a371)) = box27686_29_gram2841_run0 := by decide +kernel

private def box27686_29_gram2841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2841_run0.bind (run row27686Orientation.signs 18 0x86b996b898b69675975386719541762198a0a940974086b996b821a798b696756175a273))).map Grid.toRows)
private def box27686_29_gram2841_run32 : Option (Grid 12) := box27686_29_gram2841_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2841_run32_eq : (box27686_29_gram2841_run0.bind (run row27686Orientation.signs 18 0x86b996b898b69675975386719541762198a0a940974086b996b821a798b696756175a273)) = box27686_29_gram2841_run32 := by decide +kernel

private theorem box27686_29_gram2841_run : box27686_29_gram2840_left.bind (run row27686Orientation.signs 50 0x86b996b898b69675975386719541762198a0a940974086b996b821a798b696756175a273817321738073975391438671537140519541762198a032a0a94096b843a721a798b69675617587a3a2738173a07380735073975387a175a154a150a1a471a371) = box27686_29_gram2841_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x86b996b898b69675975386719541762198a0a940974086b996b821a798b696756175a273817321738073975391438671537140519541762198a032a0a94096b843a721a798b69675617587a3a2738173a07380735073975387a175a154a150a1a471a371 box27686_29_gram2841_run0_eq (box27686_29_gram2841_run32_eq)

def box27686_29_gram2841 : Tree 12 := .close 50 0x86b996b898b69675975386719541762198a0a940974086b996b821a798b696756175a273817321738073975391438671537140519541762198a032a0a94096b843a721a798b69675617587a3a2738173a07380735073975387a175a154a150a1a471a371
private theorem box27686_29_gram2841_checked : box27686_29_gram2841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2840_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2841_run (by decide +kernel)

private def box27686_29_gram2842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2840_right.bind (run row27686Orientation.signs 28 0x86b996b898b696759753867153719541762198a0a940213096b832a721a798b69675617587a3a2738173a0738073975387a175a154a1a371))).map Grid.toRows)
private def box27686_29_gram2842_run0 : Option (Grid 12) := box27686_29_gram2842_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2842_run0_eq : (box27686_29_gram2840_right.bind (run row27686Orientation.signs 28 0x86b996b898b696759753867153719541762198a0a940213096b832a721a798b69675617587a3a2738173a0738073975387a175a154a1a371)) = box27686_29_gram2842_run0 := by decide +kernel

private theorem box27686_29_gram2842_run : box27686_29_gram2840_right.bind (run row27686Orientation.signs 28 0x86b996b898b696759753867153719541762198a0a940213096b832a721a798b69675617587a3a2738173a0738073975387a175a154a1a371) = box27686_29_gram2842_run0 :=
  box27686_29_gram2842_run0_eq

def box27686_29_gram2842 : Tree 12 := .close 28 0x86b996b898b696759753867153719541762198a0a940213096b832a721a798b69675617587a3a2738173a0738073975387a175a154a1a371
private theorem box27686_29_gram2842_checked : box27686_29_gram2842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2840_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2842_run (by decide +kernel)

def box27686_29_gram2840 : Tree 12 := .split 44 0x96b8867176216175762161752173762132a021a76175a27398a032a0a27381732173807387a19541762132a0a940974061a5a27381732173a65376539143635287a1403132a043a732a787a35273a073a072a37153717031 1 10 (124953344986881) box27686_29_gram2841 box27686_29_gram2842
private theorem box27686_29_gram2840_checked : box27686_29_gram2840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2839_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2840_run box27686_29_gram2840_left_eq box27686_29_gram2840_right_eq box27686_29_gram2841_checked box27686_29_gram2842_checked

private def box27686_29_gram2843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2839_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621213086b996b898b6967561758671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a2738173a6539143635250a1503132a043a732a787a3a2735273a0735073a072a371537143717031))).map Grid.toRows)
private def box27686_29_gram2843_run0 : Option (Grid 12) := box27686_29_gram2843_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2843_run0_eq : (box27686_29_gram2839_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621213086b996b898b6967561758671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a2738173a6539143635250a1503132a043a732a787a3a2735273a0735073a072a371537143717031)) = box27686_29_gram2843_run0 := by decide +kernel

private def box27686_29_gram2843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2843_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6967186717621213086b996b898b6967561758671762198a032a0a9409740213021a76175))).map Grid.toRows)
private def box27686_29_gram2843_run32 : Option (Grid 12) := box27686_29_gram2843_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2843_run32_eq : (box27686_29_gram2843_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6967186717621213086b996b898b6967561758671762198a032a0a9409740213021a76175)) = box27686_29_gram2843_run32 := by decide +kernel

private theorem box27686_29_gram2843_run : box27686_29_gram2839_right.bind (run row27686Orientation.signs 53 0x86b996b898b6967186717621213086b996b898b6967561758671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a2738173a6539143635250a1503132a043a732a787a3a2735273a0735073a072a371537143717031) = box27686_29_gram2843_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b6967186717621213086b996b898b6967561758671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a2738173a6539143635250a1503132a043a732a787a3a2735273a0735073a072a371537143717031 box27686_29_gram2843_run0_eq (box27686_29_gram2843_run32_eq)

def box27686_29_gram2843 : Tree 12 := .close 53 0x86b996b898b6967186717621213086b996b898b6967561758671762198a032a0a9409740213021a76175a27381738073975387a140519541762132a0213021a761a5a2738173a6539143635250a1503132a043a732a787a3a2735273a0735073a072a371537143717031
private theorem box27686_29_gram2843_checked : box27686_29_gram2843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2839_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2843_run (by decide +kernel)

def box27686_29_gram2839 : Tree 12 := .split 12 0x637232a0a2733270a073a07275a1a4715471a37176517031 3 7 (85988642750899) box27686_29_gram2840 box27686_29_gram2843
private theorem box27686_29_gram2839_checked : box27686_29_gram2839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2831_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2839_run box27686_29_gram2839_left_eq box27686_29_gram2839_right_eq box27686_29_gram2840_checked box27686_29_gram2843_checked

def box27686_29_gram2831 : Tree 12 := .split 1 0x54a1 1 7 (-40357871039510) box27686_29_gram2832 box27686_29_gram2839
private theorem box27686_29_gram2831_checked : box27686_29_gram2831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2830_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2831_run box27686_29_gram2831_left_eq box27686_29_gram2831_right_eq box27686_29_gram2832_checked box27686_29_gram2839_checked

private def box27686_29_gram2844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2830_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_29_gram2844_run0 : Option (Grid 12) := box27686_29_gram2844_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2844_run0_eq : (box27686_29_gram2830_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_29_gram2844_run0 := by decide +kernel

private theorem box27686_29_gram2844_run : box27686_29_gram2830_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_29_gram2844_run0 :=
  box27686_29_gram2844_run0_eq

private def box27686_29_gram2844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2844_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2844_left : Option (Grid 12) := box27686_29_gram2844_leftRows.map Grid.ofRows
private theorem box27686_29_gram2844_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2844_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2844_left := by decide +kernel

private def box27686_29_gram2844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2844_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2844_right : Option (Grid 12) := box27686_29_gram2844_rightRows.map Grid.ofRows
private theorem box27686_29_gram2844_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2844_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2844_right := by decide +kernel

private def box27686_29_gram2845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2844_left.bind (run row27686Orientation.signs 9 0x76536372547132a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram2845_run0 : Option (Grid 12) := box27686_29_gram2845_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2845_run0_eq : (box27686_29_gram2844_left.bind (run row27686Orientation.signs 9 0x76536372547132a7507375a1a471a3717031)) = box27686_29_gram2845_run0 := by decide +kernel

private theorem box27686_29_gram2845_run : box27686_29_gram2844_left.bind (run row27686Orientation.signs 9 0x76536372547132a7507375a1a471a3717031) = box27686_29_gram2845_run0 :=
  box27686_29_gram2845_run0_eq

private def box27686_29_gram2845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2845_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram2845_left : Option (Grid 12) := box27686_29_gram2845_leftRows.map Grid.ofRows
private theorem box27686_29_gram2845_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2845_run0 0 0 3 7 (85988642750899) false = box27686_29_gram2845_left := by decide +kernel

private def box27686_29_gram2845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2845_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram2845_right : Option (Grid 12) := box27686_29_gram2845_rightRows.map Grid.ofRows
private theorem box27686_29_gram2845_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2845_run0 0 0 3 7 (85988642750899) true = box27686_29_gram2845_right := by decide +kernel

private def box27686_29_gram2846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2845_left.bind (run row27686Orientation.signs 32 0x213021a76175762132a021306175a2738273762132a09740213061a5a273a65376536352a05195415031403132a787a3527391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2846_run0 : Option (Grid 12) := box27686_29_gram2846_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2846_run0_eq : (box27686_29_gram2845_left.bind (run row27686Orientation.signs 32 0x213021a76175762132a021306175a2738273762132a09740213061a5a273a65376536352a05195415031403132a787a3527391436372a072a3715371437170313270)) = box27686_29_gram2846_run0 := by decide +kernel

private def box27686_29_gram2846_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2846_run0.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27686_29_gram2846_run32 : Option (Grid 12) := box27686_29_gram2846_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2846_run32_eq : (box27686_29_gram2846_run0.bind (run row27686Orientation.signs 1 0x2130)) = box27686_29_gram2846_run32 := by decide +kernel

private theorem box27686_29_gram2846_run : box27686_29_gram2845_left.bind (run row27686Orientation.signs 33 0x213021a76175762132a021306175a2738273762132a09740213061a5a273a65376536352a05195415031403132a787a3527391436372a072a3715371437170313270) = box27686_29_gram2846_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x213021a76175762132a021306175a2738273762132a09740213061a5a273a65376536352a05195415031403132a787a3527391436372a072a3715371437170313270 box27686_29_gram2846_run0_eq (box27686_29_gram2846_run32_eq)

private def box27686_29_gram2846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2846_run32 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2846_left : Option (Grid 12) := box27686_29_gram2846_leftRows.map Grid.ofRows
private theorem box27686_29_gram2846_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2846_run32 0 0 1 10 (136203488554297) false = box27686_29_gram2846_left := by decide +kernel

private def box27686_29_gram2846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2846_run32 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2846_right : Option (Grid 12) := box27686_29_gram2846_rightRows.map Grid.ofRows
private theorem box27686_29_gram2846_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2846_run32 0 0 1 10 (136203488554297) true = box27686_29_gram2846_right := by decide +kernel

private def box27686_29_gram2847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2846_left.bind (run row27686Orientation.signs 30 0x81628132826186b996b821a798b661a582738173a6719671862198a032a0a940617587a382a380a3a2738073975387a175a182a1a471a371a0517621))).map Grid.toRows)
private def box27686_29_gram2847_run0 : Option (Grid 12) := box27686_29_gram2847_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2847_run0_eq : (box27686_29_gram2846_left.bind (run row27686Orientation.signs 30 0x81628132826186b996b821a798b661a582738173a6719671862198a032a0a940617587a382a380a3a2738073975387a175a182a1a471a371a0517621)) = box27686_29_gram2847_run0 := by decide +kernel

private theorem box27686_29_gram2847_run : box27686_29_gram2846_left.bind (run row27686Orientation.signs 30 0x81628132826186b996b821a798b661a582738173a6719671862198a032a0a940617587a382a380a3a2738073975387a175a182a1a471a371a0517621) = box27686_29_gram2847_run0 :=
  box27686_29_gram2847_run0_eq

def box27686_29_gram2847 : Tree 12 := .close 30 0x81628132826186b996b821a798b661a582738173a6719671862198a032a0a940617587a382a380a3a2738073975387a175a182a1a471a371a0517621
private theorem box27686_29_gram2847_checked : box27686_29_gram2847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2846_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2847_run (by decide +kernel)

private def box27686_29_gram2848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2846_right.bind (run row27686Orientation.signs 32 0x8162813282612130321086b996b821a798b661a582a3a27381a2a372a67196718621762198a032a0a9402130321082a732a721a7617582a3a273817380739753954387a175a154a1a471a371a0517621))).map Grid.toRows)
private def box27686_29_gram2848_run0 : Option (Grid 12) := box27686_29_gram2848_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2848_run0_eq : (box27686_29_gram2846_right.bind (run row27686Orientation.signs 32 0x8162813282612130321086b996b821a798b661a582a3a27381a2a372a67196718621762198a032a0a9402130321082a732a721a7617582a3a273817380739753954387a175a154a1a471a371a0517621)) = box27686_29_gram2848_run0 := by decide +kernel

private def box27686_29_gram2848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2848_run0.bind (run row27686Orientation.signs 8 0x8162813282612130321086b996b821a7))).map Grid.toRows)
private def box27686_29_gram2848_run32 : Option (Grid 12) := box27686_29_gram2848_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2848_run32_eq : (box27686_29_gram2848_run0.bind (run row27686Orientation.signs 8 0x8162813282612130321086b996b821a7)) = box27686_29_gram2848_run32 := by decide +kernel

private theorem box27686_29_gram2848_run : box27686_29_gram2846_right.bind (run row27686Orientation.signs 40 0x8162813282612130321086b996b821a798b661a582a3a27381a2a372a67196718621762198a032a0a9402130321082a732a721a7617582a3a273817380739753954387a175a154a1a471a371a0517621) = box27686_29_gram2848_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x8162813282612130321086b996b821a798b661a582a3a27381a2a372a67196718621762198a032a0a9402130321082a732a721a7617582a3a273817380739753954387a175a154a1a471a371a0517621 box27686_29_gram2848_run0_eq (box27686_29_gram2848_run32_eq)

def box27686_29_gram2848 : Tree 12 := .close 40 0x8162813282612130321086b996b821a798b661a582a3a27381a2a372a67196718621762198a032a0a9402130321082a732a721a7617582a3a273817380739753954387a175a154a1a471a371a0517621
private theorem box27686_29_gram2848_checked : box27686_29_gram2848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2846_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2848_run (by decide +kernel)

def box27686_29_gram2846 : Tree 12 := .split 33 0x213021a76175762132a021306175a2738273762132a09740213061a5a273a65376536352a05195415031403132a787a3527391436372a072a3715371437170313270 1 10 (136203488554297) box27686_29_gram2847 box27686_29_gram2848
private theorem box27686_29_gram2846_checked : box27686_29_gram2846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2845_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2846_run box27686_29_gram2846_left_eq box27686_29_gram2846_right_eq box27686_29_gram2847_checked box27686_29_gram2848_checked

private def box27686_29_gram2849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2845_right.bind (run row27686Orientation.signs 32 0x816281328261321086b996b821a798b661a582a3a273a372a67196718621762198a02130321096b821a798b69675617582a3a2738073a37282a18621762132a02130321021a7617587a382a3a2738273a372762198a032a0a9409740213021a761a5a27380739753a653765363529571a05195415031403132a032a787a3a2735273a073975391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2849_run0 : Option (Grid 12) := box27686_29_gram2849_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2849_run0_eq : (box27686_29_gram2845_right.bind (run row27686Orientation.signs 32 0x816281328261321086b996b821a798b661a582a3a273a372a67196718621762198a02130321096b821a798b69675617582a3a2738073a37282a18621762132a02130321021a7617587a382a3a2738273a372762198a032a0a9409740213021a761a5a27380739753a653765363529571a05195415031403132a032a787a3a2735273a073975391436372a072a3715371437170313270)) = box27686_29_gram2849_run0 := by decide +kernel

private def box27686_29_gram2849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2849_run0.bind (run row27686Orientation.signs 32 0x816281328261321086b996b821a798b661a582a3a273a372a67196718621762198a02130321096b821a798b69675617582a3a2738073a37282a18621762132a02130321021a7617587a382a3a2738273a372762198a0))).map Grid.toRows)
private def box27686_29_gram2849_run32 : Option (Grid 12) := box27686_29_gram2849_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2849_run32_eq : (box27686_29_gram2849_run0.bind (run row27686Orientation.signs 32 0x816281328261321086b996b821a798b661a582a3a273a372a67196718621762198a02130321096b821a798b69675617582a3a2738073a37282a18621762132a02130321021a7617587a382a3a2738273a372762198a0)) = box27686_29_gram2849_run32 := by decide +kernel

private def box27686_29_gram2849_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2849_run32.bind (run row27686Orientation.signs 11 0x816281328261321086b996b821a798b661a582a3a273))).map Grid.toRows)
private def box27686_29_gram2849_run64 : Option (Grid 12) := box27686_29_gram2849_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2849_run64_eq : (box27686_29_gram2849_run32.bind (run row27686Orientation.signs 11 0x816281328261321086b996b821a798b661a582a3a273)) = box27686_29_gram2849_run64 := by decide +kernel

private theorem box27686_29_gram2849_run : box27686_29_gram2845_right.bind (run row27686Orientation.signs 75 0x816281328261321086b996b821a798b661a582a3a273a372a67196718621762198a02130321096b821a798b69675617582a3a2738073a37282a18621762132a02130321021a7617587a382a3a2738273a372762198a032a0a9409740213021a761a5a27380739753a653765363529571a05195415031403132a032a787a3a2735273a073975391436372a072a3715371437170313270) = box27686_29_gram2849_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x816281328261321086b996b821a798b661a582a3a273a372a67196718621762198a02130321096b821a798b69675617582a3a2738073a37282a18621762132a02130321021a7617587a382a3a2738273a372762198a032a0a9409740213021a761a5a27380739753a653765363529571a05195415031403132a032a787a3a2735273a073975391436372a072a3715371437170313270 box27686_29_gram2849_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x816281328261321086b996b821a798b661a582a3a273a372a67196718621762198a02130321096b821a798b69675617582a3a2738073a37282a18621762132a02130321021a7617587a382a3a2738273a372762198a0 box27686_29_gram2849_run32_eq (box27686_29_gram2849_run64_eq))

def box27686_29_gram2849 : Tree 12 := .close 75 0x816281328261321086b996b821a798b661a582a3a273a372a67196718621762198a02130321096b821a798b69675617582a3a2738073a37282a18621762132a02130321021a7617587a382a3a2738273a372762198a032a0a9409740213021a761a5a27380739753a653765363529571a05195415031403132a032a787a3a2735273a073975391436372a072a3715371437170313270
private theorem box27686_29_gram2849_checked : box27686_29_gram2849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2845_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2849_run (by decide +kernel)

def box27686_29_gram2845 : Tree 12 := .split 9 0x76536372547132a7507375a1a471a3717031 3 7 (85988642750899) box27686_29_gram2846 box27686_29_gram2849
private theorem box27686_29_gram2845_checked : box27686_29_gram2845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2844_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2845_run box27686_29_gram2845_left_eq box27686_29_gram2845_right_eq box27686_29_gram2846_checked box27686_29_gram2849_checked

private def box27686_29_gram2850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2844_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_29_gram2850_run0 : Option (Grid 12) := box27686_29_gram2850_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2850_run0_eq : (box27686_29_gram2844_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031)) = box27686_29_gram2850_run0 := by decide +kernel

private theorem box27686_29_gram2850_run : box27686_29_gram2844_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031) = box27686_29_gram2850_run0 :=
  box27686_29_gram2850_run0_eq

def box27686_29_gram2850 : Tree 12 := .close 23 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031
private theorem box27686_29_gram2850_checked : box27686_29_gram2850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2844_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2850_run (by decide +kernel)

def box27686_29_gram2844 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-40357871039510) box27686_29_gram2845 box27686_29_gram2850
private theorem box27686_29_gram2844_checked : box27686_29_gram2844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2830_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2844_run box27686_29_gram2844_left_eq box27686_29_gram2844_right_eq box27686_29_gram2845_checked box27686_29_gram2850_checked

def box27686_29_gram2830 : Tree 12 := .split 2 0x32707031 1 10 (130578416770589) box27686_29_gram2831 box27686_29_gram2844
theorem box27686_29_gram2830_checked : box27686_29_gram2830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2806_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2830_run box27686_29_gram2830_left_eq box27686_29_gram2830_right_eq box27686_29_gram2831_checked box27686_29_gram2844_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
