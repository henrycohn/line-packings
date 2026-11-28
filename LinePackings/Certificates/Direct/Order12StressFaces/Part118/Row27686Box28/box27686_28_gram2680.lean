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
private def box27686_28_gram2680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2679_left.bind (run row27686Orientation.signs 2 0x43a7a471))).map Grid.toRows)
private def box27686_28_gram2680_run0 : Option (Grid 12) := box27686_28_gram2680_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2680_run0_eq : (box27686_28_gram2679_left.bind (run row27686Orientation.signs 2 0x43a7a471)) = box27686_28_gram2680_run0 := by decide +kernel

private theorem box27686_28_gram2680_run : box27686_28_gram2679_left.bind (run row27686Orientation.signs 2 0x43a7a471) = box27686_28_gram2680_run0 :=
  box27686_28_gram2680_run0_eq

private def box27686_28_gram2680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2680_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2680_left : Option (Grid 12) := box27686_28_gram2680_leftRows.map Grid.ofRows
private theorem box27686_28_gram2680_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2680_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2680_left := by decide +kernel

private def box27686_28_gram2680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2680_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2680_right : Option (Grid 12) := box27686_28_gram2680_rightRows.map Grid.ofRows
private theorem box27686_28_gram2680_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2680_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2680_right := by decide +kernel

private def box27686_28_gram2681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2680_left.bind (run row27686Orientation.signs 7 0x765363729731507375a1a4717031))).map Grid.toRows)
private def box27686_28_gram2681_run0 : Option (Grid 12) := box27686_28_gram2681_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2681_run0_eq : (box27686_28_gram2680_left.bind (run row27686Orientation.signs 7 0x765363729731507375a1a4717031)) = box27686_28_gram2681_run0 := by decide +kernel

private theorem box27686_28_gram2681_run : box27686_28_gram2680_left.bind (run row27686Orientation.signs 7 0x765363729731507375a1a4717031) = box27686_28_gram2681_run0 :=
  box27686_28_gram2681_run0_eq

private def box27686_28_gram2681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2681_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2681_left : Option (Grid 12) := box27686_28_gram2681_leftRows.map Grid.ofRows
private theorem box27686_28_gram2681_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2681_run0 0 0 3 7 (73883828969325) false = box27686_28_gram2681_left := by decide +kernel

private def box27686_28_gram2681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2681_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2681_right : Option (Grid 12) := box27686_28_gram2681_rightRows.map Grid.ofRows
private theorem box27686_28_gram2681_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2681_run0 0 0 3 7 (73883828969325) true = box27686_28_gram2681_right := by decide +kernel

private def box27686_28_gram2682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2681_left.bind (run row27686Orientation.signs 32 0x61a5a62161a58193a621984084a761a587a1a62161a58193a621984084a76175807387a1762161a5819376a2a621984084a761a5807387a1a62161a5a65363529740a2735273217391439043637250314031327043a732a787a3a37153717031))).map Grid.toRows)
private def box27686_28_gram2682_run0 : Option (Grid 12) := box27686_28_gram2682_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2682_run0_eq : (box27686_28_gram2681_left.bind (run row27686Orientation.signs 32 0x61a5a62161a58193a621984084a761a587a1a62161a58193a621984084a76175807387a1762161a5819376a2a621984084a761a5807387a1a62161a5a65363529740a2735273217391439043637250314031327043a732a787a3a37153717031)) = box27686_28_gram2682_run0 := by decide +kernel

private def box27686_28_gram2682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2682_run0.bind (run row27686Orientation.signs 16 0x61a5a62161a58193a621984084a761a587a1a62161a58193a621984084a76175))).map Grid.toRows)
private def box27686_28_gram2682_run32 : Option (Grid 12) := box27686_28_gram2682_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2682_run32_eq : (box27686_28_gram2682_run0.bind (run row27686Orientation.signs 16 0x61a5a62161a58193a621984084a761a587a1a62161a58193a621984084a76175)) = box27686_28_gram2682_run32 := by decide +kernel

private theorem box27686_28_gram2682_run : box27686_28_gram2681_left.bind (run row27686Orientation.signs 48 0x61a5a62161a58193a621984084a761a587a1a62161a58193a621984084a76175807387a1762161a5819376a2a621984084a761a5807387a1a62161a5a65363529740a2735273217391439043637250314031327043a732a787a3a37153717031) = box27686_28_gram2682_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x61a5a62161a58193a621984084a761a587a1a62161a58193a621984084a76175807387a1762161a5819376a2a621984084a761a5807387a1a62161a5a65363529740a2735273217391439043637250314031327043a732a787a3a37153717031 box27686_28_gram2682_run0_eq (box27686_28_gram2682_run32_eq)

private def box27686_28_gram2682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2682_run32 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2682_left : Option (Grid 12) := box27686_28_gram2682_leftRows.map Grid.ofRows
private theorem box27686_28_gram2682_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2682_run32 0 0 1 10 (147143773887987) false = box27686_28_gram2682_left := by decide +kernel

private def box27686_28_gram2682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2682_run32 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2682_right : Option (Grid 12) := box27686_28_gram2682_rightRows.map Grid.ofRows
private theorem box27686_28_gram2682_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2682_run32 0 0 1 10 (147143773887987) true = box27686_28_gram2682_right := by decide +kernel

private def box27686_28_gram2683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2682_left.bind (run row27686Orientation.signs 32 0x8691862121a086b996b898b661a5819398739671a05197415031a621862176219840974086b961a58193a2738273807391439043967153714031a621762132a0984084a743a761a587a3a273807387a175a182a1a471a371a051a621))).map Grid.toRows)
private def box27686_28_gram2683_run0 : Option (Grid 12) := box27686_28_gram2683_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2683_run0_eq : (box27686_28_gram2682_left.bind (run row27686Orientation.signs 32 0x8691862121a086b996b898b661a5819398739671a05197415031a621862176219840974086b961a58193a2738273807391439043967153714031a621762132a0984084a743a761a587a3a273807387a175a182a1a471a371a051a621)) = box27686_28_gram2683_run0 := by decide +kernel

private def box27686_28_gram2683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2683_run0.bind (run row27686Orientation.signs 14 0x8691862121a086b996b898b661a5819398739671a05197415031a621))).map Grid.toRows)
private def box27686_28_gram2683_run32 : Option (Grid 12) := box27686_28_gram2683_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2683_run32_eq : (box27686_28_gram2683_run0.bind (run row27686Orientation.signs 14 0x8691862121a086b996b898b661a5819398739671a05197415031a621)) = box27686_28_gram2683_run32 := by decide +kernel

private theorem box27686_28_gram2683_run : box27686_28_gram2682_left.bind (run row27686Orientation.signs 46 0x8691862121a086b996b898b661a5819398739671a05197415031a621862176219840974086b961a58193a2738273807391439043967153714031a621762132a0984084a743a761a587a3a273807387a175a182a1a471a371a051a621) = box27686_28_gram2683_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x8691862121a086b996b898b661a5819398739671a05197415031a621862176219840974086b961a58193a2738273807391439043967153714031a621762132a0984084a743a761a587a3a273807387a175a182a1a471a371a051a621 box27686_28_gram2683_run0_eq (box27686_28_gram2683_run32_eq)

def box27686_28_gram2683 : Tree 12 := .close 46 0x8691862121a086b996b898b661a5819398739671a05197415031a621862176219840974086b961a58193a2738273807391439043967153714031a621762132a0984084a743a761a587a3a273807387a175a182a1a471a371a051a621
private theorem box27686_28_gram2683_checked : box27686_28_gram2683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2682_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2683_run (by decide +kernel)

private def box27686_28_gram2684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2682_right.bind (run row27686Orientation.signs 32 0x957395636372956276919671976163b996b8b39898b661a59671a6218621762192a021a0a940984086b996b884a798b661a58193807387a19671a0515031a621862176219840974086b961a58193a27382735273807391439043967153714031a6217621984084a743a732a7617587a3a273807387a175a1a471a3717621))).map Grid.toRows)
private def box27686_28_gram2684_run0 : Option (Grid 12) := box27686_28_gram2684_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2684_run0_eq : (box27686_28_gram2682_right.bind (run row27686Orientation.signs 32 0x957395636372956276919671976163b996b8b39898b661a59671a6218621762192a021a0a940984086b996b884a798b661a58193807387a19671a0515031a621862176219840974086b961a58193a27382735273807391439043967153714031a6217621984084a743a732a7617587a3a273807387a175a1a471a3717621)) = box27686_28_gram2684_run0 := by decide +kernel

private def box27686_28_gram2684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2684_run0.bind (run row27686Orientation.signs 31 0x957395636372956276919671976163b996b8b39898b661a59671a6218621762192a021a0a940984086b996b884a798b661a58193807387a19671a0515031))).map Grid.toRows)
private def box27686_28_gram2684_run32 : Option (Grid 12) := box27686_28_gram2684_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2684_run32_eq : (box27686_28_gram2684_run0.bind (run row27686Orientation.signs 31 0x957395636372956276919671976163b996b8b39898b661a59671a6218621762192a021a0a940984086b996b884a798b661a58193807387a19671a0515031)) = box27686_28_gram2684_run32 := by decide +kernel

private theorem box27686_28_gram2684_run : box27686_28_gram2682_right.bind (run row27686Orientation.signs 63 0x957395636372956276919671976163b996b8b39898b661a59671a6218621762192a021a0a940984086b996b884a798b661a58193807387a19671a0515031a621862176219840974086b961a58193a27382735273807391439043967153714031a6217621984084a743a732a7617587a3a273807387a175a1a471a3717621) = box27686_28_gram2684_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x957395636372956276919671976163b996b8b39898b661a59671a6218621762192a021a0a940984086b996b884a798b661a58193807387a19671a0515031a621862176219840974086b961a58193a27382735273807391439043967153714031a6217621984084a743a732a7617587a3a273807387a175a1a471a3717621 box27686_28_gram2684_run0_eq (box27686_28_gram2684_run32_eq)

def box27686_28_gram2684 : Tree 12 := .close 63 0x957395636372956276919671976163b996b8b39898b661a59671a6218621762192a021a0a940984086b996b884a798b661a58193807387a19671a0515031a621862176219840974086b961a58193a27382735273807391439043967153714031a6217621984084a743a732a7617587a3a273807387a175a1a471a3717621
private theorem box27686_28_gram2684_checked : box27686_28_gram2684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2682_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2684_run (by decide +kernel)

def box27686_28_gram2682 : Tree 12 := .split 48 0x61a5a62161a58193a621984084a761a587a1a62161a58193a621984084a76175807387a1762161a5819376a2a621984084a761a5807387a1a62161a5a65363529740a2735273217391439043637250314031327043a732a787a3a37153717031 1 10 (147143773887987) box27686_28_gram2683 box27686_28_gram2684
private theorem box27686_28_gram2682_checked : box27686_28_gram2682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2681_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2682_run box27686_28_gram2682_left_eq box27686_28_gram2682_right_eq box27686_28_gram2683_checked box27686_28_gram2684_checked

private def box27686_28_gram2685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2681_right.bind (run row27686Orientation.signs 29 0x76216175762161a5a62161a58193a6537653635298409740a273527321738073914390434031327084a743a732a787a36372a371537170313270))).map Grid.toRows)
private def box27686_28_gram2685_run0 : Option (Grid 12) := box27686_28_gram2685_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2685_run0_eq : (box27686_28_gram2681_right.bind (run row27686Orientation.signs 29 0x76216175762161a5a62161a58193a6537653635298409740a273527321738073914390434031327084a743a732a787a36372a371537170313270)) = box27686_28_gram2685_run0 := by decide +kernel

private theorem box27686_28_gram2685_run : box27686_28_gram2681_right.bind (run row27686Orientation.signs 29 0x76216175762161a5a62161a58193a6537653635298409740a273527321738073914390434031327084a743a732a787a36372a371537170313270) = box27686_28_gram2685_run0 :=
  box27686_28_gram2685_run0_eq

private def box27686_28_gram2685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2685_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2685_left : Option (Grid 12) := box27686_28_gram2685_leftRows.map Grid.ofRows
private theorem box27686_28_gram2685_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2685_run0 0 0 1 10 (147143773887987) false = box27686_28_gram2685_left := by decide +kernel

private def box27686_28_gram2685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2685_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2685_right : Option (Grid 12) := box27686_28_gram2685_rightRows.map Grid.ofRows
private theorem box27686_28_gram2685_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2685_run0 0 0 1 10 (147143773887987) true = box27686_28_gram2685_right := by decide +kernel

private def box27686_28_gram2686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2685_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b68193967186219840974086b961a58193827380739143904396714031a6217621984084a743a7617587a3a27387a175a1a471a371))).map Grid.toRows)
private def box27686_28_gram2686_run0 : Option (Grid 12) := box27686_28_gram2686_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2686_run0_eq : (box27686_28_gram2685_left.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b68193967186219840974086b961a58193827380739143904396714031a6217621984084a743a7617587a3a27387a175a1a471a371)) = box27686_28_gram2686_run0 := by decide +kernel

private def box27686_28_gram2686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2686_run0.bind (run row27686Orientation.signs 3 0x608280726072))).map Grid.toRows)
private def box27686_28_gram2686_run32 : Option (Grid 12) := box27686_28_gram2686_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2686_run32_eq : (box27686_28_gram2686_run0.bind (run row27686Orientation.signs 3 0x608280726072)) = box27686_28_gram2686_run32 := by decide +kernel

private theorem box27686_28_gram2686_run : box27686_28_gram2685_left.bind (run row27686Orientation.signs 35 0x60828072607276816081826186b996b898b68193967186219840974086b961a58193827380739143904396714031a6217621984084a743a7617587a3a27387a175a1a471a371) = box27686_28_gram2686_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x60828072607276816081826186b996b898b68193967186219840974086b961a58193827380739143904396714031a6217621984084a743a7617587a3a27387a175a1a471a371 box27686_28_gram2686_run0_eq (box27686_28_gram2686_run32_eq)

def box27686_28_gram2686 : Tree 12 := .close 35 0x60828072607276816081826186b996b898b68193967186219840974086b961a58193827380739143904396714031a6217621984084a743a7617587a3a27387a175a1a471a371
private theorem box27686_28_gram2686_checked : box27686_28_gram2686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2685_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2686_run (by decide +kernel)

private def box27686_28_gram2687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2685_right.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a58193a6719671862176219840974086b961a581938273807391439043a671967176219840213084a743a732a7617587a3807387a175a1a471a371))).map Grid.toRows)
private def box27686_28_gram2687_run0 : Option (Grid 12) := box27686_28_gram2687_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2687_run0_eq : (box27686_28_gram2685_right.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a58193a6719671862176219840974086b961a581938273807391439043a671967176219840213084a743a732a7617587a3807387a175a1a471a371)) = box27686_28_gram2687_run0 := by decide +kernel

private def box27686_28_gram2687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2687_run0.bind (run row27686Orientation.signs 5 0x96b898b69671862186b9))).map Grid.toRows)
private def box27686_28_gram2687_run32 : Option (Grid 12) := box27686_28_gram2687_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2687_run32_eq : (box27686_28_gram2687_run0.bind (run row27686Orientation.signs 5 0x96b898b69671862186b9)) = box27686_28_gram2687_run32 := by decide +kernel

private theorem box27686_28_gram2687_run : box27686_28_gram2685_right.bind (run row27686Orientation.signs 37 0x96b898b69671862186b996b898b661a58193a6719671862176219840974086b961a581938273807391439043a671967176219840213084a743a732a7617587a3807387a175a1a471a371) = box27686_28_gram2687_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x96b898b69671862186b996b898b661a58193a6719671862176219840974086b961a581938273807391439043a671967176219840213084a743a732a7617587a3807387a175a1a471a371 box27686_28_gram2687_run0_eq (box27686_28_gram2687_run32_eq)

def box27686_28_gram2687 : Tree 12 := .close 37 0x96b898b69671862186b996b898b661a58193a6719671862176219840974086b961a581938273807391439043a671967176219840213084a743a732a7617587a3807387a175a1a471a371
private theorem box27686_28_gram2687_checked : box27686_28_gram2687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2685_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2687_run (by decide +kernel)

def box27686_28_gram2685 : Tree 12 := .split 29 0x76216175762161a5a62161a58193a6537653635298409740a273527321738073914390434031327084a743a732a787a36372a371537170313270 1 10 (147143773887987) box27686_28_gram2686 box27686_28_gram2687
private theorem box27686_28_gram2685_checked : box27686_28_gram2685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2681_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2685_run box27686_28_gram2685_left_eq box27686_28_gram2685_right_eq box27686_28_gram2686_checked box27686_28_gram2687_checked

def box27686_28_gram2681 : Tree 12 := .split 7 0x765363729731507375a1a4717031 3 7 (73883828969325) box27686_28_gram2682 box27686_28_gram2685
private theorem box27686_28_gram2681_checked : box27686_28_gram2681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2680_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2681_run box27686_28_gram2681_left_eq box27686_28_gram2681_right_eq box27686_28_gram2682_checked box27686_28_gram2685_checked

private def box27686_28_gram2688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2680_right.bind (run row27686Orientation.signs 3 0x507375a17031))).map Grid.toRows)
private def box27686_28_gram2688_run0 : Option (Grid 12) := box27686_28_gram2688_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2688_run0_eq : (box27686_28_gram2680_right.bind (run row27686Orientation.signs 3 0x507375a17031)) = box27686_28_gram2688_run0 := by decide +kernel

private theorem box27686_28_gram2688_run : box27686_28_gram2680_right.bind (run row27686Orientation.signs 3 0x507375a17031) = box27686_28_gram2688_run0 :=
  box27686_28_gram2688_run0_eq

private def box27686_28_gram2688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2688_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2688_left : Option (Grid 12) := box27686_28_gram2688_leftRows.map Grid.ofRows
private theorem box27686_28_gram2688_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2688_run0 0 0 3 7 (73883828969325) false = box27686_28_gram2688_left := by decide +kernel

private def box27686_28_gram2688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2688_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2688_right : Option (Grid 12) := box27686_28_gram2688_rightRows.map Grid.ofRows
private theorem box27686_28_gram2688_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2688_run0 0 0 3 7 (73883828969325) true = box27686_28_gram2688_right := by decide +kernel

private def box27686_28_gram2689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2688_left.bind (run row27686Orientation.signs 25 0x762132a06175762121a761a5a2732173a653765390436352a05150314031327032a752736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2689_run0 : Option (Grid 12) := box27686_28_gram2689_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2689_run0_eq : (box27686_28_gram2688_left.bind (run row27686Orientation.signs 25 0x762132a06175762121a761a5a2732173a653765390436352a05150314031327032a752736372a072a3715371437170313270)) = box27686_28_gram2689_run0 := by decide +kernel

private theorem box27686_28_gram2689_run : box27686_28_gram2688_left.bind (run row27686Orientation.signs 25 0x762132a06175762121a761a5a2732173a653765390436352a05150314031327032a752736372a072a3715371437170313270) = box27686_28_gram2689_run0 :=
  box27686_28_gram2689_run0_eq

private def box27686_28_gram2689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2689_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2689_left : Option (Grid 12) := box27686_28_gram2689_leftRows.map Grid.ofRows
private theorem box27686_28_gram2689_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2689_run0 0 0 1 10 (147143773887987) false = box27686_28_gram2689_left := by decide +kernel

private def box27686_28_gram2689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2689_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2689_right : Option (Grid 12) := box27686_28_gram2689_rightRows.map Grid.ofRows
private theorem box27686_28_gram2689_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2689_run0 0 0 1 10 (147143773887987) true = box27686_28_gram2689_right := by decide +kernel

private def box27686_28_gram2690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2689_left.bind (run row27686Orientation.signs 30 0x86b9967161a5a05197315031a621862176219840a2738273217380739143904382a15371403132a084a743a721a7617587a3a27387a175a1a471a371))).map Grid.toRows)
private def box27686_28_gram2690_run0 : Option (Grid 12) := box27686_28_gram2690_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2690_run0_eq : (box27686_28_gram2689_left.bind (run row27686Orientation.signs 30 0x86b9967161a5a05197315031a621862176219840a2738273217380739143904382a15371403132a084a743a721a7617587a3a27387a175a1a471a371)) = box27686_28_gram2690_run0 := by decide +kernel

private theorem box27686_28_gram2690_run : box27686_28_gram2689_left.bind (run row27686Orientation.signs 30 0x86b9967161a5a05197315031a621862176219840a2738273217380739143904382a15371403132a084a743a721a7617587a3a27387a175a1a471a371) = box27686_28_gram2690_run0 :=
  box27686_28_gram2690_run0_eq

private def box27686_28_gram2690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2690_run0 0 0 1 7 (-56550100178162) false).map Grid.toRows)
private def box27686_28_gram2690_left : Option (Grid 12) := box27686_28_gram2690_leftRows.map Grid.ofRows
private theorem box27686_28_gram2690_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2690_run0 0 0 1 7 (-56550100178162) false = box27686_28_gram2690_left := by decide +kernel

private def box27686_28_gram2690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2690_run0 0 0 1 7 (-56550100178162) true).map Grid.toRows)
private def box27686_28_gram2690_right : Option (Grid 12) := box27686_28_gram2690_rightRows.map Grid.ofRows
private theorem box27686_28_gram2690_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2690_run0 0 0 1 7 (-56550100178162) true = box27686_28_gram2690_right := by decide +kernel

private def box27686_28_gram2691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2690_left.bind (run row27686Orientation.signs 31 0x98b698439671847197318621762182a0981086b984a743a781a721a798b661a587a380a3a2732173a0739143a072a6719671a471a3714371973170317621))).map Grid.toRows)
private def box27686_28_gram2691_run0 : Option (Grid 12) := box27686_28_gram2691_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2691_run0_eq : (box27686_28_gram2690_left.bind (run row27686Orientation.signs 31 0x98b698439671847197318621762182a0981086b984a743a781a721a798b661a587a380a3a2732173a0739143a072a6719671a471a3714371973170317621)) = box27686_28_gram2691_run0 := by decide +kernel

private theorem box27686_28_gram2691_run : box27686_28_gram2690_left.bind (run row27686Orientation.signs 31 0x98b698439671847197318621762182a0981086b984a743a781a721a798b661a587a380a3a2732173a0739143a072a6719671a471a3714371973170317621) = box27686_28_gram2691_run0 :=
  box27686_28_gram2691_run0_eq

def box27686_28_gram2691 : Tree 12 := .close 31 0x98b698439671847197318621762182a0981086b984a743a781a721a798b661a587a380a3a2732173a0739143a072a6719671a471a3714371973170317621
private theorem box27686_28_gram2691_checked : box27686_28_gram2691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2690_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2691_run (by decide +kernel)

private def box27686_28_gram2692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2690_right.bind (run row27686Orientation.signs 29 0x98b6967197318621762198a082a0a940213086b932a781a721a798b6617587a380a3a27391439043a07275a19671a471a3714371973170317621))).map Grid.toRows)
private def box27686_28_gram2692_run0 : Option (Grid 12) := box27686_28_gram2692_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2692_run0_eq : (box27686_28_gram2690_right.bind (run row27686Orientation.signs 29 0x98b6967197318621762198a082a0a940213086b932a781a721a798b6617587a380a3a27391439043a07275a19671a471a3714371973170317621)) = box27686_28_gram2692_run0 := by decide +kernel

private theorem box27686_28_gram2692_run : box27686_28_gram2690_right.bind (run row27686Orientation.signs 29 0x98b6967197318621762198a082a0a940213086b932a781a721a798b6617587a380a3a27391439043a07275a19671a471a3714371973170317621) = box27686_28_gram2692_run0 :=
  box27686_28_gram2692_run0_eq

def box27686_28_gram2692 : Tree 12 := .close 29 0x98b6967197318621762198a082a0a940213086b932a781a721a798b6617587a380a3a27391439043a07275a19671a471a3714371973170317621
private theorem box27686_28_gram2692_checked : box27686_28_gram2692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2690_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2692_run (by decide +kernel)

def box27686_28_gram2690 : Tree 12 := .split 30 0x86b9967161a5a05197315031a621862176219840a2738273217380739143904382a15371403132a084a743a721a7617587a3a27387a175a1a471a371 1 7 (-56550100178162) box27686_28_gram2691 box27686_28_gram2692
private theorem box27686_28_gram2690_checked : box27686_28_gram2690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2689_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2690_run box27686_28_gram2690_left_eq box27686_28_gram2690_right_eq box27686_28_gram2691_checked box27686_28_gram2692_checked

private def box27686_28_gram2693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2689_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b794b76497a3b4936493b193a983a6739863a653a382a372b1627632637182616431762132a06490a9409840213086b963b996b8b39821a798b6b29661a590a3a27382738073a3728132a6719671826140318621762192a032a0a94098409740213086b984a743a721a798b661a587a390a3a2738273807381a270a2a3729671a05197315031a6218621762132a0a94098409740213021a761a590a3a27382738073914353714031a62132a0a940213084a743a732a721a7617587a3a27387a175a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2693_run0 : Option (Grid 12) := box27686_28_gram2693_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2693_run0_eq : (box27686_28_gram2689_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b794b76497a3b4936493b193a983a6739863a653a382a372b1627632637182616431762132a06490a9409840213086b963b996b8b39821a798b6b29661a590a3a27382738073a3728132a6719671826140318621762192a032a0a94098409740213086b984a743a721a798b661a587a390a3a2738273807381a270a2a3729671a05197315031a6218621762132a0a94098409740213021a761a590a3a27382738073914353714031a62132a0a940213084a743a732a721a7617587a3a27387a175a1a471a371a051)) = box27686_28_gram2693_run0 := by decide +kernel

private def box27686_28_gram2693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2693_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5b794b76497a3b4936493b193a983a6739863a653a382a372b1627632637182616431762132a06490a9409840213086b963b996b8b39821a798b6b29661a590a3a27382738073a3728132a6719671826140318621762192a032a0a94098409740213086b984a743a721a798b661a587a390a3a2738273807381a270a2a3729671a05197315031a621))).map Grid.toRows)
private def box27686_28_gram2693_run32 : Option (Grid 12) := box27686_28_gram2693_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2693_run32_eq : (box27686_28_gram2693_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5b794b76497a3b4936493b193a983a6739863a653a382a372b1627632637182616431762132a06490a9409840213086b963b996b8b39821a798b6b29661a590a3a27382738073a3728132a6719671826140318621762192a032a0a94098409740213086b984a743a721a798b661a587a390a3a2738273807381a270a2a3729671a05197315031a621)) = box27686_28_gram2693_run32 := by decide +kernel

private def box27686_28_gram2693_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2693_run32.bind (run row27686Orientation.signs 32 0x81b6b17661a5b794b76497a3b4936493b193a983a6739863a653a382a372b1627632637182616431762132a06490a9409840213086b963b996b8b39821a798b6b29661a590a3a27382738073a372))).map Grid.toRows)
private def box27686_28_gram2693_run64 : Option (Grid 12) := box27686_28_gram2693_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2693_run64_eq : (box27686_28_gram2693_run32.bind (run row27686Orientation.signs 32 0x81b6b17661a5b794b76497a3b4936493b193a983a6739863a653a382a372b1627632637182616431762132a06490a9409840213086b963b996b8b39821a798b6b29661a590a3a27382738073a372)) = box27686_28_gram2693_run64 := by decide +kernel

private def box27686_28_gram2693_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2693_run64.bind (run row27686Orientation.signs 7 0x81b6b17661a5b794b76497a3b493))).map Grid.toRows)
private def box27686_28_gram2693_run96 : Option (Grid 12) := box27686_28_gram2693_run96Rows.map Grid.ofRows
private theorem box27686_28_gram2693_run96_eq : (box27686_28_gram2693_run64.bind (run row27686Orientation.signs 7 0x81b6b17661a5b794b76497a3b493)) = box27686_28_gram2693_run96 := by decide +kernel

private theorem box27686_28_gram2693_run : box27686_28_gram2689_right.bind (run row27686Orientation.signs 103 0x81b6b17661a5b794b76497a3b4936493b193a983a6739863a653a382a372b1627632637182616431762132a06490a9409840213086b963b996b8b39821a798b6b29661a590a3a27382738073a3728132a6719671826140318621762192a032a0a94098409740213086b984a743a721a798b661a587a390a3a2738273807381a270a2a3729671a05197315031a6218621762132a0a94098409740213021a761a590a3a27382738073914353714031a62132a0a940213084a743a732a721a7617587a3a27387a175a1a471a371a051) = box27686_28_gram2693_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0x81b6b17661a5b794b76497a3b4936493b193a983a6739863a653a382a372b1627632637182616431762132a06490a9409840213086b963b996b8b39821a798b6b29661a590a3a27382738073a3728132a6719671826140318621762192a032a0a94098409740213086b984a743a721a798b661a587a390a3a2738273807381a270a2a3729671a05197315031a6218621762132a0a94098409740213021a761a590a3a27382738073914353714031a62132a0a940213084a743a732a721a7617587a3a27387a175a1a471a371a051 box27686_28_gram2693_run0_eq (run_from_eq row27686Orientation.signs 32 39 0x81b6b17661a5b794b76497a3b4936493b193a983a6739863a653a382a372b1627632637182616431762132a06490a9409840213086b963b996b8b39821a798b6b29661a590a3a27382738073a3728132a6719671826140318621762192a032a0a94098409740213086b984a743a721a798b661a587a390a3a2738273807381a270a2a3729671a05197315031a621 box27686_28_gram2693_run32_eq (run_from_eq row27686Orientation.signs 32 7 0x81b6b17661a5b794b76497a3b4936493b193a983a6739863a653a382a372b1627632637182616431762132a06490a9409840213086b963b996b8b39821a798b6b29661a590a3a27382738073a372 box27686_28_gram2693_run64_eq (box27686_28_gram2693_run96_eq)))

def box27686_28_gram2693 : Tree 12 := .close 103 0x81b6b17661a5b794b76497a3b4936493b193a983a6739863a653a382a372b1627632637182616431762132a06490a9409840213086b963b996b8b39821a798b6b29661a590a3a27382738073a3728132a6719671826140318621762192a032a0a94098409740213086b984a743a721a798b661a587a390a3a2738273807381a270a2a3729671a05197315031a6218621762132a0a94098409740213021a761a590a3a27382738073914353714031a62132a0a940213084a743a732a721a7617587a3a27387a175a1a471a371a051
private theorem box27686_28_gram2693_checked : box27686_28_gram2693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2689_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2693_run (by decide +kernel)

def box27686_28_gram2689 : Tree 12 := .split 25 0x762132a06175762121a761a5a2732173a653765390436352a05150314031327032a752736372a072a3715371437170313270 1 10 (147143773887987) box27686_28_gram2690 box27686_28_gram2693
private theorem box27686_28_gram2689_checked : box27686_28_gram2689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2688_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2689_run box27686_28_gram2689_left_eq box27686_28_gram2689_right_eq box27686_28_gram2690_checked box27686_28_gram2693_checked

private def box27686_28_gram2694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2688_right.bind (run row27686Orientation.signs 29 0x61a5a671762121306175762132a06175a273762132a0213021a761a5a273a65376536352327032a75273a0736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2694_run0 : Option (Grid 12) := box27686_28_gram2694_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2694_run0_eq : (box27686_28_gram2688_right.bind (run row27686Orientation.signs 29 0x61a5a671762121306175762132a06175a273762132a0213021a761a5a273a65376536352327032a75273a0736372a072a3715371437170313270)) = box27686_28_gram2694_run0 := by decide +kernel

private theorem box27686_28_gram2694_run : box27686_28_gram2688_right.bind (run row27686Orientation.signs 29 0x61a5a671762121306175762132a06175a273762132a0213021a761a5a273a65376536352327032a75273a0736372a072a3715371437170313270) = box27686_28_gram2694_run0 :=
  box27686_28_gram2694_run0_eq

private def box27686_28_gram2694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2694_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2694_left : Option (Grid 12) := box27686_28_gram2694_leftRows.map Grid.ofRows
private theorem box27686_28_gram2694_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2694_run0 0 0 1 10 (147143773887987) false = box27686_28_gram2694_left := by decide +kernel

private def box27686_28_gram2694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2694_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2694_right : Option (Grid 12) := box27686_28_gram2694_rightRows.map Grid.ofRows
private theorem box27686_28_gram2694_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2694_run0 0 0 1 10 (147143773887987) true = box27686_28_gram2694_right := by decide +kernel

private def box27686_28_gram2695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2694_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621984086b996b884a798b680a287328132967163718261862186b996b898b661a5a67196718621762198409740213086b921a798b661a5a2738273807370a2a6719671a051973150318621762132a098409740213021a761a5a2738273807391439043a67153714031762132a084a743a721a761a587a3a27387a175a1a671a471a3717621))).map Grid.toRows)
private def box27686_28_gram2695_run0 : Option (Grid 12) := box27686_28_gram2695_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2695_run0_eq : (box27686_28_gram2694_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621984086b996b884a798b680a287328132967163718261862186b996b898b661a5a67196718621762198409740213086b921a798b661a5a2738273807370a2a6719671a051973150318621762132a098409740213021a761a5a2738273807391439043a67153714031762132a084a743a721a761a587a3a27387a175a1a671a471a3717621)) = box27686_28_gram2695_run0 := by decide +kernel

private def box27686_28_gram2695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2695_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621984086b996b884a798b680a287328132967163718261862186b996b898b661a5a67196718621762198409740213086b921a798b661a5a2738273807370a2a6719671a051))).map Grid.toRows)
private def box27686_28_gram2695_run32 : Option (Grid 12) := box27686_28_gram2695_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2695_run32_eq : (box27686_28_gram2695_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621984086b996b884a798b680a287328132967163718261862186b996b898b661a5a67196718621762198409740213086b921a798b661a5a2738273807370a2a6719671a051)) = box27686_28_gram2695_run32 := by decide +kernel

private def box27686_28_gram2695_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2695_run32.bind (run row27686Orientation.signs 7 0x63b996b8b39898b68621984086b9))).map Grid.toRows)
private def box27686_28_gram2695_run64 : Option (Grid 12) := box27686_28_gram2695_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2695_run64_eq : (box27686_28_gram2695_run32.bind (run row27686Orientation.signs 7 0x63b996b8b39898b68621984086b9)) = box27686_28_gram2695_run64 := by decide +kernel

private theorem box27686_28_gram2695_run : box27686_28_gram2694_left.bind (run row27686Orientation.signs 71 0x63b996b8b39898b68621984086b996b884a798b680a287328132967163718261862186b996b898b661a5a67196718621762198409740213086b921a798b661a5a2738273807370a2a6719671a051973150318621762132a098409740213021a761a5a2738273807391439043a67153714031762132a084a743a721a761a587a3a27387a175a1a671a471a3717621) = box27686_28_gram2695_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x63b996b8b39898b68621984086b996b884a798b680a287328132967163718261862186b996b898b661a5a67196718621762198409740213086b921a798b661a5a2738273807370a2a6719671a051973150318621762132a098409740213021a761a5a2738273807391439043a67153714031762132a084a743a721a761a587a3a27387a175a1a671a471a3717621 box27686_28_gram2695_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b68621984086b996b884a798b680a287328132967163718261862186b996b898b661a5a67196718621762198409740213086b921a798b661a5a2738273807370a2a6719671a051 box27686_28_gram2695_run32_eq (box27686_28_gram2695_run64_eq))

def box27686_28_gram2695 : Tree 12 := .close 71 0x63b996b8b39898b68621984086b996b884a798b680a287328132967163718261862186b996b898b661a5a67196718621762198409740213086b921a798b661a5a2738273807370a2a6719671a051973150318621762132a098409740213021a761a5a2738273807391439043a67153714031762132a084a743a721a761a587a3a27387a175a1a671a471a3717621
private theorem box27686_28_gram2695_checked : box27686_28_gram2695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2694_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2695_run (by decide +kernel)

private def box27686_28_gram2696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2694_right.bind (run row27686Orientation.signs 32 0xa283a273a382a3728271826182a02130321086b932a781a721a798b661a587a38673a273a372a6719671637197317621a3216321984097402130321084a721a761a587a3a27380739143a3727032a6714031762132a0213043a732a721a761a587a3a27387a1a671a471a3717621))).map Grid.toRows)
private def box27686_28_gram2696_run0 : Option (Grid 12) := box27686_28_gram2696_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2696_run0_eq : (box27686_28_gram2694_right.bind (run row27686Orientation.signs 32 0xa283a273a382a3728271826182a02130321086b932a781a721a798b661a587a38673a273a372a6719671637197317621a3216321984097402130321084a721a761a587a3a27380739143a3727032a6714031762132a0213043a732a721a761a587a3a27387a1a671a471a3717621)) = box27686_28_gram2696_run0 := by decide +kernel

private def box27686_28_gram2696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2696_run0.bind (run row27686Orientation.signs 23 0xa283a273a382a3728271826182a02130321086b932a781a721a798b661a587a38673a273a372a671967163719731))).map Grid.toRows)
private def box27686_28_gram2696_run32 : Option (Grid 12) := box27686_28_gram2696_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2696_run32_eq : (box27686_28_gram2696_run0.bind (run row27686Orientation.signs 23 0xa283a273a382a3728271826182a02130321086b932a781a721a798b661a587a38673a273a372a671967163719731)) = box27686_28_gram2696_run32 := by decide +kernel

private theorem box27686_28_gram2696_run : box27686_28_gram2694_right.bind (run row27686Orientation.signs 55 0xa283a273a382a3728271826182a02130321086b932a781a721a798b661a587a38673a273a372a6719671637197317621a3216321984097402130321084a721a761a587a3a27380739143a3727032a6714031762132a0213043a732a721a761a587a3a27387a1a671a471a3717621) = box27686_28_gram2696_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa283a273a382a3728271826182a02130321086b932a781a721a798b661a587a38673a273a372a6719671637197317621a3216321984097402130321084a721a761a587a3a27380739143a3727032a6714031762132a0213043a732a721a761a587a3a27387a1a671a471a3717621 box27686_28_gram2696_run0_eq (box27686_28_gram2696_run32_eq)

def box27686_28_gram2696 : Tree 12 := .close 55 0xa283a273a382a3728271826182a02130321086b932a781a721a798b661a587a38673a273a372a6719671637197317621a3216321984097402130321084a721a761a587a3a27380739143a3727032a6714031762132a0213043a732a721a761a587a3a27387a1a671a471a3717621
private theorem box27686_28_gram2696_checked : box27686_28_gram2696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2694_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2696_run (by decide +kernel)

def box27686_28_gram2694 : Tree 12 := .split 29 0x61a5a671762121306175762132a06175a273762132a0213021a761a5a273a65376536352327032a75273a0736372a072a3715371437170313270 1 10 (147143773887987) box27686_28_gram2695 box27686_28_gram2696
private theorem box27686_28_gram2694_checked : box27686_28_gram2694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2688_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2694_run box27686_28_gram2694_left_eq box27686_28_gram2694_right_eq box27686_28_gram2695_checked box27686_28_gram2696_checked

def box27686_28_gram2688 : Tree 12 := .split 3 0x507375a17031 3 7 (73883828969325) box27686_28_gram2689 box27686_28_gram2694
private theorem box27686_28_gram2688_checked : box27686_28_gram2688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2680_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2688_run box27686_28_gram2688_left_eq box27686_28_gram2688_right_eq box27686_28_gram2689_checked box27686_28_gram2694_checked

def box27686_28_gram2680 : Tree 12 := .split 2 0x43a7a471 1 7 (-62104447762052) box27686_28_gram2681 box27686_28_gram2688
theorem box27686_28_gram2680_checked : box27686_28_gram2680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2679_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2680_run box27686_28_gram2680_left_eq box27686_28_gram2680_right_eq box27686_28_gram2681_checked box27686_28_gram2688_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
