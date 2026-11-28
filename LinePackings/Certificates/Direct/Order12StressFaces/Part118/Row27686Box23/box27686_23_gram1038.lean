module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1037_left.bind (run row27686Orientation.signs 10 0x213032102130321021736372321087a32173a371))).map Grid.toRows)
private def box27686_23_gram1038_run0 : Option (Grid 12) := box27686_23_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1038_run0_eq : (box27686_23_gram1037_left.bind (run row27686Orientation.signs 10 0x213032102130321021736372321087a32173a371)) = box27686_23_gram1038_run0 := by decide +kernel

private theorem box27686_23_gram1038_run : box27686_23_gram1037_left.bind (run row27686Orientation.signs 10 0x213032102130321021736372321087a32173a371) = box27686_23_gram1038_run0 :=
  box27686_23_gram1038_run0_eq

private def box27686_23_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1038_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1038_left : Option (Grid 12) := box27686_23_gram1038_leftRows.map Grid.ofRows
private theorem box27686_23_gram1038_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1038_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1038_left := by decide +kernel

private def box27686_23_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1038_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1038_right : Option (Grid 12) := box27686_23_gram1038_rightRows.map Grid.ofRows
private theorem box27686_23_gram1038_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1038_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1038_right := by decide +kernel

private def box27686_23_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1038_left.bind (run row27686Orientation.signs 32 0x81732173807387a184735273817387a132108173217387a1817387a132108173217387a1817387a132108173217387a13210817387a1847153714371403143a78173217387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram1039_run0 : Option (Grid 12) := box27686_23_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1039_run0_eq : (box27686_23_gram1038_left.bind (run row27686Orientation.signs 32 0x81732173807387a184735273817387a132108173217387a1817387a132108173217387a1817387a132108173217387a13210817387a1847153714371403143a78173217387a175a1a471a37143717031)) = box27686_23_gram1039_run0 := by decide +kernel

private def box27686_23_gram1039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1039_run0.bind (run row27686Orientation.signs 8 0x81732173807387a184735273817387a1))).map Grid.toRows)
private def box27686_23_gram1039_run32 : Option (Grid 12) := box27686_23_gram1039_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1039_run32_eq : (box27686_23_gram1039_run0.bind (run row27686Orientation.signs 8 0x81732173807387a184735273817387a1)) = box27686_23_gram1039_run32 := by decide +kernel

private theorem box27686_23_gram1039_run : box27686_23_gram1038_left.bind (run row27686Orientation.signs 40 0x81732173807387a184735273817387a132108173217387a1817387a132108173217387a1817387a132108173217387a13210817387a1847153714371403143a78173217387a175a1a471a37143717031) = box27686_23_gram1039_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x81732173807387a184735273817387a132108173217387a1817387a132108173217387a1817387a132108173217387a13210817387a1847153714371403143a78173217387a175a1a471a37143717031 box27686_23_gram1039_run0_eq (box27686_23_gram1039_run32_eq)

private def box27686_23_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1039_run32 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1039_left : Option (Grid 12) := box27686_23_gram1039_leftRows.map Grid.ofRows
private theorem box27686_23_gram1039_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1039_run32 0 0 1 10 (105745263104631) false = box27686_23_gram1039_left := by decide +kernel

private def box27686_23_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1039_run32 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1039_right : Option (Grid 12) := box27686_23_gram1039_rightRows.map Grid.ofRows
private theorem box27686_23_gram1039_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1039_run32 0 0 1 10 (105745263104631) true = box27686_23_gram1039_right := by decide +kernel

private def box27686_23_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1039_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661758173807387a19671973186217621984096b861a59174849397838273817321738073a6537653635287a1847153718621984061a584938273527381738073a653635287a175a184a1a471a37198403210))).map Grid.toRows)
private def box27686_23_gram1040_run0 : Option (Grid 12) := box27686_23_gram1040_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1040_run0_eq : (box27686_23_gram1039_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661758173807387a19671973186217621984096b861a59174849397838273817321738073a6537653635287a1847153718621984061a584938273527381738073a653635287a175a184a1a471a37198403210)) = box27686_23_gram1040_run0 := by decide +kernel

private def box27686_23_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1040_run0.bind (run row27686Orientation.signs 15 0x70627681608186b996b898b661758173807387a196719731862176219840))).map Grid.toRows)
private def box27686_23_gram1040_run32 : Option (Grid 12) := box27686_23_gram1040_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1040_run32_eq : (box27686_23_gram1040_run0.bind (run row27686Orientation.signs 15 0x70627681608186b996b898b661758173807387a196719731862176219840)) = box27686_23_gram1040_run32 := by decide +kernel

private theorem box27686_23_gram1040_run : box27686_23_gram1039_left.bind (run row27686Orientation.signs 47 0x70627681608186b996b898b661758173807387a19671973186217621984096b861a59174849397838273817321738073a6537653635287a1847153718621984061a584938273527381738073a653635287a175a184a1a471a37198403210) = box27686_23_gram1040_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x70627681608186b996b898b661758173807387a19671973186217621984096b861a59174849397838273817321738073a6537653635287a1847153718621984061a584938273527381738073a653635287a175a184a1a471a37198403210 box27686_23_gram1040_run0_eq (box27686_23_gram1040_run32_eq)

def box27686_23_gram1040 : Tree 12 := .close 47 0x70627681608186b996b898b661758173807387a19671973186217621984096b861a59174849397838273817321738073a6537653635287a1847153718621984061a584938273527381738073a653635287a175a184a1a471a37198403210
private theorem box27686_23_gram1040_checked : box27686_23_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1039_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1040_run (by decide +kernel)

private def box27686_23_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1039_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984096b86175978382738173807387a18471862176219840914061a582738173217380739753a653765395439143635287a184a15471537195414031321084a75273817387a175a154a1))).map Grid.toRows)
private def box27686_23_gram1041_run0 : Option (Grid 12) := box27686_23_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1041_run0_eq : (box27686_23_gram1039_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984096b86175978382738173807387a18471862176219840914061a582738173217380739753a653765395439143635287a184a15471537195414031321084a75273817387a175a154a1)) = box27686_23_gram1041_run0 := by decide +kernel

private def box27686_23_gram1041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1041_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186217621984096b8617597838273))).map Grid.toRows)
private def box27686_23_gram1041_run32 : Option (Grid 12) := box27686_23_gram1041_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1041_run32_eq : (box27686_23_gram1041_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186217621984096b8617597838273)) = box27686_23_gram1041_run32 := by decide +kernel

private theorem box27686_23_gram1041_run : box27686_23_gram1039_right.bind (run row27686Orientation.signs 43 0x86b996b898b6967186217621984096b86175978382738173807387a18471862176219840914061a582738173217380739753a653765395439143635287a184a15471537195414031321084a75273817387a175a154a1) = box27686_23_gram1041_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b6967186217621984096b86175978382738173807387a18471862176219840914061a582738173217380739753a653765395439143635287a184a15471537195414031321084a75273817387a175a154a1 box27686_23_gram1041_run0_eq (box27686_23_gram1041_run32_eq)

def box27686_23_gram1041 : Tree 12 := .close 43 0x86b996b898b6967186217621984096b86175978382738173807387a18471862176219840914061a582738173217380739753a653765395439143635287a184a15471537195414031321084a75273817387a175a154a1
private theorem box27686_23_gram1041_checked : box27686_23_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1039_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1041_run (by decide +kernel)

def box27686_23_gram1039 : Tree 12 := .split 40 0x81732173807387a184735273817387a132108173217387a1817387a132108173217387a1817387a132108173217387a13210817387a1847153714371403143a78173217387a175a1a471a37143717031 1 10 (105745263104631) box27686_23_gram1040 box27686_23_gram1041
private theorem box27686_23_gram1039_checked : box27686_23_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1038_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1039_run box27686_23_gram1039_left_eq box27686_23_gram1039_right_eq box27686_23_gram1040_checked box27686_23_gram1041_checked

private def box27686_23_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1038_right.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a17621213032106175817387a1762161757621213032102130321081732173615287a121303210527381732173765387a1537140312130321043a78173217387a175a1a471a371437170313210))).map Grid.toRows)
private def box27686_23_gram1042_run0 : Option (Grid 12) := box27686_23_gram1042_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1042_run0_eq : (box27686_23_gram1038_right.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a17621213032106175817387a1762161757621213032102130321081732173615287a121303210527381732173765387a1537140312130321043a78173217387a175a1a471a371437170313210)) = box27686_23_gram1042_run0 := by decide +kernel

private def box27686_23_gram1042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1042_run0.bind (run row27686Orientation.signs 12 0x817387a1817387a1817387a17621213032106175817387a1))).map Grid.toRows)
private def box27686_23_gram1042_run32 : Option (Grid 12) := box27686_23_gram1042_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1042_run32_eq : (box27686_23_gram1042_run0.bind (run row27686Orientation.signs 12 0x817387a1817387a1817387a17621213032106175817387a1)) = box27686_23_gram1042_run32 := by decide +kernel

private theorem box27686_23_gram1042_run : box27686_23_gram1038_right.bind (run row27686Orientation.signs 44 0x817387a1817387a1817387a17621213032106175817387a1762161757621213032102130321081732173615287a121303210527381732173765387a1537140312130321043a78173217387a175a1a471a371437170313210) = box27686_23_gram1042_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x817387a1817387a1817387a17621213032106175817387a1762161757621213032102130321081732173615287a121303210527381732173765387a1537140312130321043a78173217387a175a1a471a371437170313210 box27686_23_gram1042_run0_eq (box27686_23_gram1042_run32_eq)

private def box27686_23_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1042_run32 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1042_left : Option (Grid 12) := box27686_23_gram1042_leftRows.map Grid.ofRows
private theorem box27686_23_gram1042_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1042_run32 0 0 1 10 (105745263104631) false = box27686_23_gram1042_left := by decide +kernel

private def box27686_23_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1042_run32 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1042_right : Option (Grid 12) := box27686_23_gram1042_rightRows.map Grid.ofRows
private theorem box27686_23_gram1042_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1042_run32 0 0 1 10 (105745263104631) true = box27686_23_gram1042_right := by decide +kernel

private def box27686_23_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1042_left.bind (run row27686Orientation.signs 25 0x86b996b898b686719840964096b864a5807387a184a1a681867164715471a6216021984084a76175a2738173807387a175a1))).map Grid.toRows)
private def box27686_23_gram1043_run0 : Option (Grid 12) := box27686_23_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1043_run0_eq : (box27686_23_gram1042_left.bind (run row27686Orientation.signs 25 0x86b996b898b686719840964096b864a5807387a184a1a681867164715471a6216021984084a76175a2738173807387a175a1)) = box27686_23_gram1043_run0 := by decide +kernel

private theorem box27686_23_gram1043_run : box27686_23_gram1042_left.bind (run row27686Orientation.signs 25 0x86b996b898b686719840964096b864a5807387a184a1a681867164715471a6216021984084a76175a2738173807387a175a1) = box27686_23_gram1043_run0 :=
  box27686_23_gram1043_run0_eq

def box27686_23_gram1043 : Tree 12 := .close 25 0x86b996b898b686719840964096b864a5807387a184a1a681867164715471a6216021984084a76175a2738173807387a175a1
private theorem box27686_23_gram1043_checked : box27686_23_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1042_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1043_run (by decide +kernel)

private def box27686_23_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1042_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a561758273817387a1a681867176219840964096b864a561a58173807387a184a1a6818671647154714031a6216021984084a743a76175a2738173807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram1044_run0 : Option (Grid 12) := box27686_23_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1044_run0_eq : (box27686_23_gram1042_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a561758273817387a1a681867176219840964096b864a561a58173807387a184a1a6818671647154714031a6216021984084a743a76175a2738173807387a175a154a1a471a371)) = box27686_23_gram1044_run0 := by decide +kernel

private def box27686_23_gram1044_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1044_run0.bind (run row27686Orientation.signs 8 0x826186b996b898b661a5617582738173))).map Grid.toRows)
private def box27686_23_gram1044_run32 : Option (Grid 12) := box27686_23_gram1044_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1044_run32_eq : (box27686_23_gram1044_run0.bind (run row27686Orientation.signs 8 0x826186b996b898b661a5617582738173)) = box27686_23_gram1044_run32 := by decide +kernel

private theorem box27686_23_gram1044_run : box27686_23_gram1042_right.bind (run row27686Orientation.signs 40 0x826186b996b898b661a561758273817387a1a681867176219840964096b864a561a58173807387a184a1a6818671647154714031a6216021984084a743a76175a2738173807387a175a154a1a471a371) = box27686_23_gram1044_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x826186b996b898b661a561758273817387a1a681867176219840964096b864a561a58173807387a184a1a6818671647154714031a6216021984084a743a76175a2738173807387a175a154a1a471a371 box27686_23_gram1044_run0_eq (box27686_23_gram1044_run32_eq)

def box27686_23_gram1044 : Tree 12 := .close 40 0x826186b996b898b661a561758273817387a1a681867176219840964096b864a561a58173807387a184a1a6818671647154714031a6216021984084a743a76175a2738173807387a175a154a1a471a371
private theorem box27686_23_gram1044_checked : box27686_23_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1042_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1044_run (by decide +kernel)

def box27686_23_gram1042 : Tree 12 := .split 44 0x817387a1817387a1817387a17621213032106175817387a1762161757621213032102130321081732173615287a121303210527381732173765387a1537140312130321043a78173217387a175a1a471a371437170313210 1 10 (105745263104631) box27686_23_gram1043 box27686_23_gram1044
private theorem box27686_23_gram1042_checked : box27686_23_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1038_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1042_run box27686_23_gram1042_left_eq box27686_23_gram1042_right_eq box27686_23_gram1043_checked box27686_23_gram1044_checked

def box27686_23_gram1038 : Tree 12 := .split 10 0x213032102130321021736372321087a32173a371 1 7 (-37428029159915) box27686_23_gram1039 box27686_23_gram1042
theorem box27686_23_gram1038_checked : box27686_23_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1037_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1038_run box27686_23_gram1038_left_eq box27686_23_gram1038_right_eq box27686_23_gram1039_checked box27686_23_gram1042_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
