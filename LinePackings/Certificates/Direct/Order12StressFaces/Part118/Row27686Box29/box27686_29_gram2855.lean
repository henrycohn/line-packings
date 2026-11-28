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
private def box27686_29_gram2855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2854_left.bind (run row27686Orientation.signs 7 0x76536372507375a1a47197317031))).map Grid.toRows)
private def box27686_29_gram2855_run0 : Option (Grid 12) := box27686_29_gram2855_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2855_run0_eq : (box27686_29_gram2854_left.bind (run row27686Orientation.signs 7 0x76536372507375a1a47197317031)) = box27686_29_gram2855_run0 := by decide +kernel

private theorem box27686_29_gram2855_run : box27686_29_gram2854_left.bind (run row27686Orientation.signs 7 0x76536372507375a1a47197317031) = box27686_29_gram2855_run0 :=
  box27686_29_gram2855_run0_eq

private def box27686_29_gram2855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2855_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram2855_left : Option (Grid 12) := box27686_29_gram2855_leftRows.map Grid.ofRows
private theorem box27686_29_gram2855_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2855_run0 0 0 3 7 (74241901894555) false = box27686_29_gram2855_left := by decide +kernel

private def box27686_29_gram2855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2855_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram2855_right : Option (Grid 12) := box27686_29_gram2855_rightRows.map Grid.ofRows
private theorem box27686_29_gram2855_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2855_run0 0 0 3 7 (74241901894555) true = box27686_29_gram2855_right := by decide +kernel

private def box27686_29_gram2856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2855_left.bind (run row27686Orientation.signs 32 0x61757621617581937621984084a761a5807376a287a1a62161a5a62161a5a62161a5a65363529740a273527321739143904363724031327043a732a787a3a37153717031))).map Grid.toRows)
private def box27686_29_gram2856_run0 : Option (Grid 12) := box27686_29_gram2856_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2856_run0_eq : (box27686_29_gram2855_left.bind (run row27686Orientation.signs 32 0x61757621617581937621984084a761a5807376a287a1a62161a5a62161a5a62161a5a65363529740a273527321739143904363724031327043a732a787a3a37153717031)) = box27686_29_gram2856_run0 := by decide +kernel

private def box27686_29_gram2856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2856_run0.bind (run row27686Orientation.signs 2 0x61757621))).map Grid.toRows)
private def box27686_29_gram2856_run32 : Option (Grid 12) := box27686_29_gram2856_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2856_run32_eq : (box27686_29_gram2856_run0.bind (run row27686Orientation.signs 2 0x61757621)) = box27686_29_gram2856_run32 := by decide +kernel

private theorem box27686_29_gram2856_run : box27686_29_gram2855_left.bind (run row27686Orientation.signs 34 0x61757621617581937621984084a761a5807376a287a1a62161a5a62161a5a62161a5a65363529740a273527321739143904363724031327043a732a787a3a37153717031) = box27686_29_gram2856_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61757621617581937621984084a761a5807376a287a1a62161a5a62161a5a62161a5a65363529740a273527321739143904363724031327043a732a787a3a37153717031 box27686_29_gram2856_run0_eq (box27686_29_gram2856_run32_eq)

private def box27686_29_gram2856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2856_run32 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2856_left : Option (Grid 12) := box27686_29_gram2856_leftRows.map Grid.ofRows
private theorem box27686_29_gram2856_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2856_run32 0 0 1 10 (147453632121714) false = box27686_29_gram2856_left := by decide +kernel

private def box27686_29_gram2856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2856_run32 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2856_right : Option (Grid 12) := box27686_29_gram2856_rightRows.map Grid.ofRows
private theorem box27686_29_gram2856_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2856_run32 0 0 1 10 (147453632121714) true = box27686_29_gram2856_right := by decide +kernel

private def box27686_29_gram2857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2856_left.bind (run row27686Orientation.signs 32 0x869186b996b898b6862121a0984086b996b884a798b661a58193807387a19671a05197415031a621862176219840974086b961a581938273807391439043967153714031a6217621984084a743a761a587a3a273807387a175a1a471a371a621))).map Grid.toRows)
private def box27686_29_gram2857_run0 : Option (Grid 12) := box27686_29_gram2857_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2857_run0_eq : (box27686_29_gram2856_left.bind (run row27686Orientation.signs 32 0x869186b996b898b6862121a0984086b996b884a798b661a58193807387a19671a05197415031a621862176219840974086b961a581938273807391439043967153714031a6217621984084a743a761a587a3a273807387a175a1a471a371a621)) = box27686_29_gram2857_run0 := by decide +kernel

private def box27686_29_gram2857_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2857_run0.bind (run row27686Orientation.signs 16 0x869186b996b898b6862121a0984086b996b884a798b661a58193807387a19671))).map Grid.toRows)
private def box27686_29_gram2857_run32 : Option (Grid 12) := box27686_29_gram2857_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2857_run32_eq : (box27686_29_gram2857_run0.bind (run row27686Orientation.signs 16 0x869186b996b898b6862121a0984086b996b884a798b661a58193807387a19671)) = box27686_29_gram2857_run32 := by decide +kernel

private theorem box27686_29_gram2857_run : box27686_29_gram2856_left.bind (run row27686Orientation.signs 48 0x869186b996b898b6862121a0984086b996b884a798b661a58193807387a19671a05197415031a621862176219840974086b961a581938273807391439043967153714031a6217621984084a743a761a587a3a273807387a175a1a471a371a621) = box27686_29_gram2857_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x869186b996b898b6862121a0984086b996b884a798b661a58193807387a19671a05197415031a621862176219840974086b961a581938273807391439043967153714031a6217621984084a743a761a587a3a273807387a175a1a471a371a621 box27686_29_gram2857_run0_eq (box27686_29_gram2857_run32_eq)

def box27686_29_gram2857 : Tree 12 := .close 48 0x869186b996b898b6862121a0984086b996b884a798b661a58193807387a19671a05197415031a621862176219840974086b961a581938273807391439043967153714031a6217621984084a743a761a587a3a273807387a175a1a471a371a621
private theorem box27686_29_gram2857_checked : box27686_29_gram2857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2856_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2857_run (by decide +kernel)

private def box27686_29_gram2858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2856_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b69671826186217621984086b996b884a798b661a58193807387a19671a6218621762121a0984086b984a798b661a58193807387a19671a0515031a621862176219840974086b961a58193a2738273807391439043967153714031a6217621984084a743a732a7617587a3a273807387a175a1a471a3717621))).map Grid.toRows)
private def box27686_29_gram2858_run0 : Option (Grid 12) := box27686_29_gram2858_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2858_run0_eq : (box27686_29_gram2856_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b69671826186217621984086b996b884a798b661a58193807387a19671a6218621762121a0984086b984a798b661a58193807387a19671a0515031a621862176219840974086b961a58193a2738273807391439043967153714031a6217621984084a743a732a7617587a3a273807387a175a1a471a3717621)) = box27686_29_gram2858_run0 := by decide +kernel

private def box27686_29_gram2858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2858_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b69671826186217621984086b996b884a798b661a58193807387a19671a6218621762121a0984086b984a798b661a58193807387a19671a051))).map Grid.toRows)
private def box27686_29_gram2858_run32 : Option (Grid 12) := box27686_29_gram2858_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2858_run32_eq : (box27686_29_gram2858_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b69671826186217621984086b996b884a798b661a58193807387a19671a6218621762121a0984086b984a798b661a58193807387a19671a051)) = box27686_29_gram2858_run32 := by decide +kernel

private def box27686_29_gram2858_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2858_run32.bind (run row27686Orientation.signs 1 0x8691))).map Grid.toRows)
private def box27686_29_gram2858_run64 : Option (Grid 12) := box27686_29_gram2858_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2858_run64_eq : (box27686_29_gram2858_run32.bind (run row27686Orientation.signs 1 0x8691)) = box27686_29_gram2858_run64 := by decide +kernel

private theorem box27686_29_gram2858_run : box27686_29_gram2856_right.bind (run row27686Orientation.signs 65 0x8691862186b996b898b69671826186217621984086b996b884a798b661a58193807387a19671a6218621762121a0984086b984a798b661a58193807387a19671a0515031a621862176219840974086b961a58193a2738273807391439043967153714031a6217621984084a743a732a7617587a3a273807387a175a1a471a3717621) = box27686_29_gram2858_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x8691862186b996b898b69671826186217621984086b996b884a798b661a58193807387a19671a6218621762121a0984086b984a798b661a58193807387a19671a0515031a621862176219840974086b961a58193a2738273807391439043967153714031a6217621984084a743a732a7617587a3a273807387a175a1a471a3717621 box27686_29_gram2858_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x8691862186b996b898b69671826186217621984086b996b884a798b661a58193807387a19671a6218621762121a0984086b984a798b661a58193807387a19671a051 box27686_29_gram2858_run32_eq (box27686_29_gram2858_run64_eq))

def box27686_29_gram2858 : Tree 12 := .close 65 0x8691862186b996b898b69671826186217621984086b996b884a798b661a58193807387a19671a6218621762121a0984086b984a798b661a58193807387a19671a0515031a621862176219840974086b961a58193a2738273807391439043967153714031a6217621984084a743a732a7617587a3a273807387a175a1a471a3717621
private theorem box27686_29_gram2858_checked : box27686_29_gram2858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2856_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2858_run (by decide +kernel)

def box27686_29_gram2856 : Tree 12 := .split 34 0x61757621617581937621984084a761a5807376a287a1a62161a5a62161a5a62161a5a65363529740a273527321739143904363724031327043a732a787a3a37153717031 1 10 (147453632121714) box27686_29_gram2857 box27686_29_gram2858
private theorem box27686_29_gram2856_checked : box27686_29_gram2856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2855_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2856_run box27686_29_gram2856_left_eq box27686_29_gram2856_right_eq box27686_29_gram2857_checked box27686_29_gram2858_checked

private def box27686_29_gram2859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2855_right.bind (run row27686Orientation.signs 32 0x84a7617587a17621617581937621984084a761a5a62161a58073a62161a5a653765363529740a27352732173914390434031327043a732a787a36372a3715371327170313270))).map Grid.toRows)
private def box27686_29_gram2859_run0 : Option (Grid 12) := box27686_29_gram2859_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2859_run0_eq : (box27686_29_gram2855_right.bind (run row27686Orientation.signs 32 0x84a7617587a17621617581937621984084a761a5a62161a58073a62161a5a653765363529740a27352732173914390434031327043a732a787a36372a3715371327170313270)) = box27686_29_gram2859_run0 := by decide +kernel

private def box27686_29_gram2859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2859_run0.bind (run row27686Orientation.signs 3 0x84a7617587a1))).map Grid.toRows)
private def box27686_29_gram2859_run32 : Option (Grid 12) := box27686_29_gram2859_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2859_run32_eq : (box27686_29_gram2859_run0.bind (run row27686Orientation.signs 3 0x84a7617587a1)) = box27686_29_gram2859_run32 := by decide +kernel

private theorem box27686_29_gram2859_run : box27686_29_gram2855_right.bind (run row27686Orientation.signs 35 0x84a7617587a17621617581937621984084a761a5a62161a58073a62161a5a653765363529740a27352732173914390434031327043a732a787a36372a3715371327170313270) = box27686_29_gram2859_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x84a7617587a17621617581937621984084a761a5a62161a58073a62161a5a653765363529740a27352732173914390434031327043a732a787a36372a3715371327170313270 box27686_29_gram2859_run0_eq (box27686_29_gram2859_run32_eq)

private def box27686_29_gram2859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2859_run32 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2859_left : Option (Grid 12) := box27686_29_gram2859_leftRows.map Grid.ofRows
private theorem box27686_29_gram2859_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2859_run32 0 0 1 10 (147453632121714) false = box27686_29_gram2859_left := by decide +kernel

private def box27686_29_gram2859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2859_run32 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2859_right : Option (Grid 12) := box27686_29_gram2859_rightRows.map Grid.ofRows
private theorem box27686_29_gram2859_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2859_run32 0 0 1 10 (147453632121714) true = box27686_29_gram2859_right := by decide +kernel

private def box27686_29_gram2860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2859_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a58193a67196718621762121a09840974086b984a798b661a58193807387a19671a051974190315031a621862176219840974086b984a761a58193827380739143904387a1967153714031a6217621984084a743a7617587a38193a27387a175a1a471a37176219840))).map Grid.toRows)
private def box27686_29_gram2860_run0 : Option (Grid 12) := box27686_29_gram2860_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2860_run0_eq : (box27686_29_gram2859_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a58193a67196718621762121a09840974086b984a798b661a58193807387a19671a051974190315031a621862176219840974086b984a761a58193827380739143904387a1967153714031a6217621984084a743a7617587a38193a27387a175a1a471a37176219840)) = box27686_29_gram2860_run0 := by decide +kernel

private def box27686_29_gram2860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2860_run0.bind (run row27686Orientation.signs 28 0xa283a273a382826186b996b898b661a58193a67196718621762121a09840974086b984a798b661a58193807387a19671a051974190315031))).map Grid.toRows)
private def box27686_29_gram2860_run32 : Option (Grid 12) := box27686_29_gram2860_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2860_run32_eq : (box27686_29_gram2860_run0.bind (run row27686Orientation.signs 28 0xa283a273a382826186b996b898b661a58193a67196718621762121a09840974086b984a798b661a58193807387a19671a051974190315031)) = box27686_29_gram2860_run32 := by decide +kernel

private theorem box27686_29_gram2860_run : box27686_29_gram2859_left.bind (run row27686Orientation.signs 60 0xa283a273a382826186b996b898b661a58193a67196718621762121a09840974086b984a798b661a58193807387a19671a051974190315031a621862176219840974086b984a761a58193827380739143904387a1967153714031a6217621984084a743a7617587a38193a27387a175a1a471a37176219840) = box27686_29_gram2860_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xa283a273a382826186b996b898b661a58193a67196718621762121a09840974086b984a798b661a58193807387a19671a051974190315031a621862176219840974086b984a761a58193827380739143904387a1967153714031a6217621984084a743a7617587a38193a27387a175a1a471a37176219840 box27686_29_gram2860_run0_eq (box27686_29_gram2860_run32_eq)

def box27686_29_gram2860 : Tree 12 := .close 60 0xa283a273a382826186b996b898b661a58193a67196718621762121a09840974086b984a798b661a58193807387a19671a051974190315031a621862176219840974086b984a761a58193827380739143904387a1967153714031a6217621984084a743a7617587a38193a27387a175a1a471a37176219840
private theorem box27686_29_gram2860_checked : box27686_29_gram2860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2859_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2860_run (by decide +kernel)

private def box27686_29_gram2861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2859_right.bind (run row27686Orientation.signs 32 0x409884a798b680728732967182618621762186b996b898b661a58193a671984086b984a798b661a5807387a1a6719671862176219840974086b961a581938273807391439043a6719671403176219840213084a743a732a7617587a3807387a175a1a471a371))).map Grid.toRows)
private def box27686_29_gram2861_run0 : Option (Grid 12) := box27686_29_gram2861_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2861_run0_eq : (box27686_29_gram2859_right.bind (run row27686Orientation.signs 32 0x409884a798b680728732967182618621762186b996b898b661a58193a671984086b984a798b661a5807387a1a6719671862176219840974086b961a581938273807391439043a6719671403176219840213084a743a732a7617587a3807387a175a1a471a371)) = box27686_29_gram2861_run0 := by decide +kernel

private def box27686_29_gram2861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2861_run0.bind (run row27686Orientation.signs 19 0x409884a798b680728732967182618621762186b996b898b661a58193a671984086b984a798b6))).map Grid.toRows)
private def box27686_29_gram2861_run32 : Option (Grid 12) := box27686_29_gram2861_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2861_run32_eq : (box27686_29_gram2861_run0.bind (run row27686Orientation.signs 19 0x409884a798b680728732967182618621762186b996b898b661a58193a671984086b984a798b6)) = box27686_29_gram2861_run32 := by decide +kernel

private theorem box27686_29_gram2861_run : box27686_29_gram2859_right.bind (run row27686Orientation.signs 51 0x409884a798b680728732967182618621762186b996b898b661a58193a671984086b984a798b661a5807387a1a6719671862176219840974086b961a581938273807391439043a6719671403176219840213084a743a732a7617587a3807387a175a1a471a371) = box27686_29_gram2861_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x409884a798b680728732967182618621762186b996b898b661a58193a671984086b984a798b661a5807387a1a6719671862176219840974086b961a581938273807391439043a6719671403176219840213084a743a732a7617587a3807387a175a1a471a371 box27686_29_gram2861_run0_eq (box27686_29_gram2861_run32_eq)

def box27686_29_gram2861 : Tree 12 := .close 51 0x409884a798b680728732967182618621762186b996b898b661a58193a671984086b984a798b661a5807387a1a6719671862176219840974086b961a581938273807391439043a6719671403176219840213084a743a732a7617587a3807387a175a1a471a371
private theorem box27686_29_gram2861_checked : box27686_29_gram2861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2859_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2861_run (by decide +kernel)

def box27686_29_gram2859 : Tree 12 := .split 35 0x84a7617587a17621617581937621984084a761a5a62161a58073a62161a5a653765363529740a27352732173914390434031327043a732a787a36372a3715371327170313270 1 10 (147453632121714) box27686_29_gram2860 box27686_29_gram2861
private theorem box27686_29_gram2859_checked : box27686_29_gram2859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2855_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2859_run box27686_29_gram2859_left_eq box27686_29_gram2859_right_eq box27686_29_gram2860_checked box27686_29_gram2861_checked

def box27686_29_gram2855 : Tree 12 := .split 7 0x76536372507375a1a47197317031 3 7 (74241901894555) box27686_29_gram2856 box27686_29_gram2859
theorem box27686_29_gram2855_checked : box27686_29_gram2855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2854_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2855_run box27686_29_gram2855_left_eq box27686_29_gram2855_right_eq box27686_29_gram2856_checked box27686_29_gram2859_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
