module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram655_right.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box27686_10_gram665_run0 : Option (Grid 12) := box27686_10_gram665_run0Rows.map Grid.ofRows
private theorem box27686_10_gram665_run0_eq : (box27686_10_gram655_right.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_10_gram665_run0 := by decide +kernel

private theorem box27686_10_gram665_run : box27686_10_gram655_right.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_10_gram665_run0 :=
  box27686_10_gram665_run0_eq

private def box27686_10_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram665_run0 0 0 3 7 (73581334389453) false).map Grid.toRows)
private def box27686_10_gram665_left : Option (Grid 12) := box27686_10_gram665_leftRows.map Grid.ofRows
private theorem box27686_10_gram665_left_eq : splitChild? row27686Orientation.signs box27686_10_gram665_run0 0 0 3 7 (73581334389453) false = box27686_10_gram665_left := by decide +kernel

private def box27686_10_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram665_run0 0 0 3 7 (73581334389453) true).map Grid.toRows)
private def box27686_10_gram665_right : Option (Grid 12) := box27686_10_gram665_rightRows.map Grid.ofRows
private theorem box27686_10_gram665_right_eq : splitChild? row27686Orientation.signs box27686_10_gram665_run0 0 0 3 7 (73581334389453) true = box27686_10_gram665_right := by decide +kernel

private def box27686_10_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram665_left.bind (run row27686Orientation.signs 16 0x213032108173765387a121306320321081732173607287a19230213032102173))).map Grid.toRows)
private def box27686_10_gram666_run0 : Option (Grid 12) := box27686_10_gram666_run0Rows.map Grid.ofRows
private theorem box27686_10_gram666_run0_eq : (box27686_10_gram665_left.bind (run row27686Orientation.signs 16 0x213032108173765387a121306320321081732173607287a19230213032102173)) = box27686_10_gram666_run0 := by decide +kernel

private theorem box27686_10_gram666_run : box27686_10_gram665_left.bind (run row27686Orientation.signs 16 0x213032108173765387a121306320321081732173607287a19230213032102173) = box27686_10_gram666_run0 :=
  box27686_10_gram666_run0_eq

private def box27686_10_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram666_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram666_left : Option (Grid 12) := box27686_10_gram666_leftRows.map Grid.ofRows
private theorem box27686_10_gram666_left_eq : splitChild? row27686Orientation.signs box27686_10_gram666_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram666_left := by decide +kernel

private def box27686_10_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram666_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram666_right : Option (Grid 12) := box27686_10_gram666_rightRows.map Grid.ofRows
private theorem box27686_10_gram666_right_eq : splitChild? row27686Orientation.signs box27686_10_gram666_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram666_right := by decide +kernel

private def box27686_10_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram666_left.bind (run row27686Orientation.signs 32 0x61a58193a2732173a65391749783635287a181939840321084935273217384a1403198403210849384732173914387a15371437198306320321043a7817321738073a072607287a175a1a471a3717031))).map Grid.toRows)
private def box27686_10_gram667_run0 : Option (Grid 12) := box27686_10_gram667_run0Rows.map Grid.ofRows
private theorem box27686_10_gram667_run0_eq : (box27686_10_gram666_left.bind (run row27686Orientation.signs 32 0x61a58193a2732173a65391749783635287a181939840321084935273217384a1403198403210849384732173914387a15371437198306320321043a7817321738073a072607287a175a1a471a3717031)) = box27686_10_gram667_run0 := by decide +kernel

private def box27686_10_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram667_run0.bind (run row27686Orientation.signs 8 0x61a58193a2732173a653917497836352))).map Grid.toRows)
private def box27686_10_gram667_run32 : Option (Grid 12) := box27686_10_gram667_run32Rows.map Grid.ofRows
private theorem box27686_10_gram667_run32_eq : (box27686_10_gram667_run0.bind (run row27686Orientation.signs 8 0x61a58193a2732173a653917497836352)) = box27686_10_gram667_run32 := by decide +kernel

private theorem box27686_10_gram667_run : box27686_10_gram666_left.bind (run row27686Orientation.signs 40 0x61a58193a2732173a65391749783635287a181939840321084935273217384a1403198403210849384732173914387a15371437198306320321043a7817321738073a072607287a175a1a471a3717031) = box27686_10_gram667_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a58193a2732173a65391749783635287a181939840321084935273217384a1403198403210849384732173914387a15371437198306320321043a7817321738073a072607287a175a1a471a3717031 box27686_10_gram667_run0_eq (box27686_10_gram667_run32_eq)

private def box27686_10_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram667_run32 0 0 1 10 (100724403282854) false).map Grid.toRows)
private def box27686_10_gram667_left : Option (Grid 12) := box27686_10_gram667_leftRows.map Grid.ofRows
private theorem box27686_10_gram667_left_eq : splitChild? row27686Orientation.signs box27686_10_gram667_run32 0 0 1 10 (100724403282854) false = box27686_10_gram667_left := by decide +kernel

private def box27686_10_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram667_run32 0 0 1 10 (100724403282854) true).map Grid.toRows)
private def box27686_10_gram667_right : Option (Grid 12) := box27686_10_gram667_rightRows.map Grid.ofRows
private theorem box27686_10_gram667_right_eq : splitChild? row27686Orientation.signs box27686_10_gram667_run32 0 0 1 10 (100724403282854) true = box27686_10_gram667_right := by decide +kernel

private def box27686_10_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram667_left.bind (run row27686Orientation.signs 32 0x956396539643637295627632967164717651645195417621762063b961a960a996b8b39861a5a685a97491749783857352739173a653635287a1547153719731862192a0984061a5a9749174a9839783a273827352738173a073807387a175a184a1a471a371a621))).map Grid.toRows)
private def box27686_10_gram668_run0 : Option (Grid 12) := box27686_10_gram668_run0Rows.map Grid.ofRows
private theorem box27686_10_gram668_run0_eq : (box27686_10_gram667_left.bind (run row27686Orientation.signs 32 0x956396539643637295627632967164717651645195417621762063b961a960a996b8b39861a5a685a97491749783857352739173a653635287a1547153719731862192a0984061a5a9749174a9839783a273827352738173a073807387a175a184a1a471a371a621)) = box27686_10_gram668_run0 := by decide +kernel

private def box27686_10_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram668_run0.bind (run row27686Orientation.signs 20 0x956396539643637295627632967164717651645195417621762063b961a960a996b8b39861a5a685))).map Grid.toRows)
private def box27686_10_gram668_run32 : Option (Grid 12) := box27686_10_gram668_run32Rows.map Grid.ofRows
private theorem box27686_10_gram668_run32_eq : (box27686_10_gram668_run0.bind (run row27686Orientation.signs 20 0x956396539643637295627632967164717651645195417621762063b961a960a996b8b39861a5a685)) = box27686_10_gram668_run32 := by decide +kernel

private theorem box27686_10_gram668_run : box27686_10_gram667_left.bind (run row27686Orientation.signs 52 0x956396539643637295627632967164717651645195417621762063b961a960a996b8b39861a5a685a97491749783857352739173a653635287a1547153719731862192a0984061a5a9749174a9839783a273827352738173a073807387a175a184a1a471a371a621) = box27686_10_gram668_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x956396539643637295627632967164717651645195417621762063b961a960a996b8b39861a5a685a97491749783857352739173a653635287a1547153719731862192a0984061a5a9749174a9839783a273827352738173a073807387a175a184a1a471a371a621 box27686_10_gram668_run0_eq (box27686_10_gram668_run32_eq)

def box27686_10_gram668 : Tree 12 := .close 52 0x956396539643637295627632967164717651645195417621762063b961a960a996b8b39861a5a685a97491749783857352739173a653635287a1547153719731862192a0984061a5a9749174a9839783a273827352738173a073807387a175a184a1a471a371a621
private theorem box27686_10_gram668_checked : box27686_10_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram667_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram668_run (by decide +kernel)

private def box27686_10_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram667_right.bind (run row27686Orientation.signs 25 0x98b6967186719731762196b861a59174978387a1a6218621984061a5a273827381738073a653765387a175a184a1a471a371))).map Grid.toRows)
private def box27686_10_gram669_run0 : Option (Grid 12) := box27686_10_gram669_run0Rows.map Grid.ofRows
private theorem box27686_10_gram669_run0_eq : (box27686_10_gram667_right.bind (run row27686Orientation.signs 25 0x98b6967186719731762196b861a59174978387a1a6218621984061a5a273827381738073a653765387a175a184a1a471a371)) = box27686_10_gram669_run0 := by decide +kernel

private theorem box27686_10_gram669_run : box27686_10_gram667_right.bind (run row27686Orientation.signs 25 0x98b6967186719731762196b861a59174978387a1a6218621984061a5a273827381738073a653765387a175a184a1a471a371) = box27686_10_gram669_run0 :=
  box27686_10_gram669_run0_eq

def box27686_10_gram669 : Tree 12 := .close 25 0x98b6967186719731762196b861a59174978387a1a6218621984061a5a273827381738073a653765387a175a184a1a471a371
private theorem box27686_10_gram669_checked : box27686_10_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram667_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram669_run (by decide +kernel)

def box27686_10_gram667 : Tree 12 := .split 40 0x61a58193a2732173a65391749783635287a181939840321084935273217384a1403198403210849384732173914387a15371437198306320321043a7817321738073a072607287a175a1a471a3717031 1 10 (100724403282854) box27686_10_gram668 box27686_10_gram669
private theorem box27686_10_gram667_checked : box27686_10_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram666_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram667_run box27686_10_gram667_left_eq box27686_10_gram667_right_eq box27686_10_gram668_checked box27686_10_gram669_checked

private def box27686_10_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram666_right.bind (run row27686Orientation.signs 32 0x8641649096b884a798b664a561a5617581736072873287a1a68176816081a671967186718261762198402130321096b884a7a68561759783827381738073975387a1867185719541762198402130321084a761a581738073a65376539143635287a1537140312130321043a752738173217387a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_10_gram670_run0 : Option (Grid 12) := box27686_10_gram670_run0Rows.map Grid.ofRows
private theorem box27686_10_gram670_run0_eq : (box27686_10_gram666_right.bind (run row27686Orientation.signs 32 0x8641649096b884a798b664a561a5617581736072873287a1a68176816081a671967186718261762198402130321096b884a7a68561759783827381738073975387a1867185719541762198402130321084a761a581738073a65376539143635287a1537140312130321043a752738173217387a175a1a4715471a371537143717031)) = box27686_10_gram670_run0 := by decide +kernel

private def box27686_10_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram670_run0.bind (run row27686Orientation.signs 32 0x8641649096b884a798b664a561a5617581736072873287a1a68176816081a671967186718261762198402130321096b884a7a68561759783827381738073975387a1))).map Grid.toRows)
private def box27686_10_gram670_run32 : Option (Grid 12) := box27686_10_gram670_run32Rows.map Grid.ofRows
private theorem box27686_10_gram670_run32_eq : (box27686_10_gram670_run0.bind (run row27686Orientation.signs 32 0x8641649096b884a798b664a561a5617581736072873287a1a68176816081a671967186718261762198402130321096b884a7a68561759783827381738073975387a1)) = box27686_10_gram670_run32 := by decide +kernel

private def box27686_10_gram670_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram670_run32.bind (run row27686Orientation.signs 1 0x8641))).map Grid.toRows)
private def box27686_10_gram670_run64 : Option (Grid 12) := box27686_10_gram670_run64Rows.map Grid.ofRows
private theorem box27686_10_gram670_run64_eq : (box27686_10_gram670_run32.bind (run row27686Orientation.signs 1 0x8641)) = box27686_10_gram670_run64 := by decide +kernel

private theorem box27686_10_gram670_run : box27686_10_gram666_right.bind (run row27686Orientation.signs 65 0x8641649096b884a798b664a561a5617581736072873287a1a68176816081a671967186718261762198402130321096b884a7a68561759783827381738073975387a1867185719541762198402130321084a761a581738073a65376539143635287a1537140312130321043a752738173217387a175a1a4715471a371537143717031) = box27686_10_gram670_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x8641649096b884a798b664a561a5617581736072873287a1a68176816081a671967186718261762198402130321096b884a7a68561759783827381738073975387a1867185719541762198402130321084a761a581738073a65376539143635287a1537140312130321043a752738173217387a175a1a4715471a371537143717031 box27686_10_gram670_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x8641649096b884a798b664a561a5617581736072873287a1a68176816081a671967186718261762198402130321096b884a7a68561759783827381738073975387a1 box27686_10_gram670_run32_eq (box27686_10_gram670_run64_eq))

def box27686_10_gram670 : Tree 12 := .close 65 0x8641649096b884a798b664a561a5617581736072873287a1a68176816081a671967186718261762198402130321096b884a7a68561759783827381738073975387a1867185719541762198402130321084a761a581738073a65376539143635287a1537140312130321043a752738173217387a175a1a4715471a371537143717031
private theorem box27686_10_gram670_checked : box27686_10_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram666_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram670_run (by decide +kernel)

def box27686_10_gram666 : Tree 12 := .split 16 0x213032108173765387a121306320321081732173607287a19230213032102173 1 7 (-30660818386996) box27686_10_gram667 box27686_10_gram670
private theorem box27686_10_gram666_checked : box27686_10_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram665_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram666_run box27686_10_gram666_left_eq box27686_10_gram666_right_eq box27686_10_gram667_checked box27686_10_gram670_checked

private theorem box27686_10_gram671_run : box27686_10_gram665_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram665_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram665_right

private def box27686_10_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram665_right 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram671_left : Option (Grid 12) := box27686_10_gram671_leftRows.map Grid.ofRows
private theorem box27686_10_gram671_left_eq : splitChild? row27686Orientation.signs box27686_10_gram665_right 0 0 1 7 (-30660818386996) false = box27686_10_gram671_left := by decide +kernel

private def box27686_10_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram665_right 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram671_right : Option (Grid 12) := box27686_10_gram671_rightRows.map Grid.ofRows
private theorem box27686_10_gram671_right_eq : splitChild? row27686Orientation.signs box27686_10_gram665_right 0 0 1 7 (-30660818386996) true = box27686_10_gram671_right := by decide +kernel

private def box27686_10_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram671_left.bind (run row27686Orientation.signs 32 0x819391749783607287a1819391737653632091749783607287a181937653984063209174978387a184a18193984084a021739143607253714371403184903270984084a743a7a0738073a07287a175a1a471a3717031))).map Grid.toRows)
private def box27686_10_gram672_run0 : Option (Grid 12) := box27686_10_gram672_run0Rows.map Grid.ofRows
private theorem box27686_10_gram672_run0_eq : (box27686_10_gram671_left.bind (run row27686Orientation.signs 32 0x819391749783607287a1819391737653632091749783607287a181937653984063209174978387a184a18193984084a021739143607253714371403184903270984084a743a7a0738073a07287a175a1a471a3717031)) = box27686_10_gram672_run0 := by decide +kernel

private def box27686_10_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram672_run0.bind (run row27686Orientation.signs 11 0x819391749783607287a1819391737653632091749783))).map Grid.toRows)
private def box27686_10_gram672_run32 : Option (Grid 12) := box27686_10_gram672_run32Rows.map Grid.ofRows
private theorem box27686_10_gram672_run32_eq : (box27686_10_gram672_run0.bind (run row27686Orientation.signs 11 0x819391749783607287a1819391737653632091749783)) = box27686_10_gram672_run32 := by decide +kernel

private theorem box27686_10_gram672_run : box27686_10_gram671_left.bind (run row27686Orientation.signs 43 0x819391749783607287a1819391737653632091749783607287a181937653984063209174978387a184a18193984084a021739143607253714371403184903270984084a743a7a0738073a07287a175a1a471a3717031) = box27686_10_gram672_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x819391749783607287a1819391737653632091749783607287a181937653984063209174978387a184a18193984084a021739143607253714371403184903270984084a743a7a0738073a07287a175a1a471a3717031 box27686_10_gram672_run0_eq (box27686_10_gram672_run32_eq)

private def box27686_10_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram672_run32 0 0 1 10 (100724403282854) false).map Grid.toRows)
private def box27686_10_gram672_left : Option (Grid 12) := box27686_10_gram672_leftRows.map Grid.ofRows
private theorem box27686_10_gram672_left_eq : splitChild? row27686Orientation.signs box27686_10_gram672_run32 0 0 1 10 (100724403282854) false = box27686_10_gram672_left := by decide +kernel

private def box27686_10_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram672_run32 0 0 1 10 (100724403282854) true).map Grid.toRows)
private def box27686_10_gram672_right : Option (Grid 12) := box27686_10_gram672_rightRows.map Grid.ofRows
private theorem box27686_10_gram672_right_eq : splitChild? row27686Orientation.signs box27686_10_gram672_run32 0 0 1 10 (100724403282854) true = box27686_10_gram672_right := by decide +kernel

private def box27686_10_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram672_left.bind (run row27686Orientation.signs 32 0x861086b961a960a996b896a586a561a5a685a97491749783857381738073a65386536072635287a1957185719541534197319031984081939783527391738073765387a18471547153715341903191748193a98397839173984387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_10_gram673_run0 : Option (Grid 12) := box27686_10_gram673_run0Rows.map Grid.ofRows
private theorem box27686_10_gram673_run0_eq : (box27686_10_gram672_left.bind (run row27686Orientation.signs 32 0x861086b961a960a996b896a586a561a5a685a97491749783857381738073a65386536072635287a1957185719541534197319031984081939783527391738073765387a18471547153715341903191748193a98397839173984387a175a184a154a1a471a371)) = box27686_10_gram673_run0 := by decide +kernel

private def box27686_10_gram673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram673_run0.bind (run row27686Orientation.signs 19 0x861086b961a960a996b896a586a561a5a685a97491749783857381738073a653865360726352))).map Grid.toRows)
private def box27686_10_gram673_run32 : Option (Grid 12) := box27686_10_gram673_run32Rows.map Grid.ofRows
private theorem box27686_10_gram673_run32_eq : (box27686_10_gram673_run0.bind (run row27686Orientation.signs 19 0x861086b961a960a996b896a586a561a5a685a97491749783857381738073a653865360726352)) = box27686_10_gram673_run32 := by decide +kernel

private theorem box27686_10_gram673_run : box27686_10_gram672_left.bind (run row27686Orientation.signs 51 0x861086b961a960a996b896a586a561a5a685a97491749783857381738073a65386536072635287a1957185719541534197319031984081939783527391738073765387a18471547153715341903191748193a98397839173984387a175a184a154a1a471a371) = box27686_10_gram673_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x861086b961a960a996b896a586a561a5a685a97491749783857381738073a65386536072635287a1957185719541534197319031984081939783527391738073765387a18471547153715341903191748193a98397839173984387a175a184a154a1a471a371 box27686_10_gram673_run0_eq (box27686_10_gram673_run32_eq)

def box27686_10_gram673 : Tree 12 := .close 51 0x861086b961a960a996b896a586a561a5a685a97491749783857381738073a65386536072635287a1957185719541534197319031984081939783527391738073765387a18471547153715341903191748193a98397839173984387a175a184a154a1a471a371
private theorem box27686_10_gram673_checked : box27686_10_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram672_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram673_run (by decide +kernel)

private def box27686_10_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram672_right.bind (run row27686Orientation.signs 31 0x7196617591749783763263b996b8b39897318621984086a561a584938073a65376536352857184715371403143a78273527387a175a184a1a471a3716320))).map Grid.toRows)
private def box27686_10_gram674_run0 : Option (Grid 12) := box27686_10_gram674_run0Rows.map Grid.ofRows
private theorem box27686_10_gram674_run0_eq : (box27686_10_gram672_right.bind (run row27686Orientation.signs 31 0x7196617591749783763263b996b8b39897318621984086a561a584938073a65376536352857184715371403143a78273527387a175a184a1a471a3716320)) = box27686_10_gram674_run0 := by decide +kernel

private theorem box27686_10_gram674_run : box27686_10_gram672_right.bind (run row27686Orientation.signs 31 0x7196617591749783763263b996b8b39897318621984086a561a584938073a65376536352857184715371403143a78273527387a175a184a1a471a3716320) = box27686_10_gram674_run0 :=
  box27686_10_gram674_run0_eq

def box27686_10_gram674 : Tree 12 := .close 31 0x7196617591749783763263b996b8b39897318621984086a561a584938073a65376536352857184715371403143a78273527387a175a184a1a471a3716320
private theorem box27686_10_gram674_checked : box27686_10_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram672_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram674_run (by decide +kernel)

def box27686_10_gram672 : Tree 12 := .split 43 0x819391749783607287a1819391737653632091749783607287a181937653984063209174978387a184a18193984084a021739143607253714371403184903270984084a743a7a0738073a07287a175a1a471a3717031 1 10 (100724403282854) box27686_10_gram673 box27686_10_gram674
private theorem box27686_10_gram672_checked : box27686_10_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram671_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram672_run box27686_10_gram672_left_eq box27686_10_gram672_right_eq box27686_10_gram673_checked box27686_10_gram674_checked

private def box27686_10_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram671_right.bind (run row27686Orientation.signs 14 0x21303210817387a121303210817387a1213032102173537143717031))).map Grid.toRows)
private def box27686_10_gram675_run0 : Option (Grid 12) := box27686_10_gram675_run0Rows.map Grid.ofRows
private theorem box27686_10_gram675_run0_eq : (box27686_10_gram671_right.bind (run row27686Orientation.signs 14 0x21303210817387a121303210817387a1213032102173537143717031)) = box27686_10_gram675_run0 := by decide +kernel

private theorem box27686_10_gram675_run : box27686_10_gram671_right.bind (run row27686Orientation.signs 14 0x21303210817387a121303210817387a1213032102173537143717031) = box27686_10_gram675_run0 :=
  box27686_10_gram675_run0_eq

private def box27686_10_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram675_run0 0 0 1 10 (100724403282854) false).map Grid.toRows)
private def box27686_10_gram675_left : Option (Grid 12) := box27686_10_gram675_leftRows.map Grid.ofRows
private theorem box27686_10_gram675_left_eq : splitChild? row27686Orientation.signs box27686_10_gram675_run0 0 0 1 10 (100724403282854) false = box27686_10_gram675_left := by decide +kernel

private def box27686_10_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram675_run0 0 0 1 10 (100724403282854) true).map Grid.toRows)
private def box27686_10_gram675_right : Option (Grid 12) := box27686_10_gram675_rightRows.map Grid.ofRows
private theorem box27686_10_gram675_right_eq : splitChild? row27686Orientation.signs box27686_10_gram675_run0 0 0 1 10 (100724403282854) true = box27686_10_gram675_right := by decide +kernel

private def box27686_10_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram675_left.bind (run row27686Orientation.signs 32 0x8064649396838073637260727062763264a1a68176816081a6719671849096b863a864a5a685637561759783857387a186714051a6217621984061a5817380735073a6537653635287a184a154715371632084a743a7a27352738173607287a175a1a471a371))).map Grid.toRows)
private def box27686_10_gram676_run0 : Option (Grid 12) := box27686_10_gram676_run0Rows.map Grid.ofRows
private theorem box27686_10_gram676_run0_eq : (box27686_10_gram675_left.bind (run row27686Orientation.signs 32 0x8064649396838073637260727062763264a1a68176816081a6719671849096b863a864a5a685637561759783857387a186714051a6217621984061a5817380735073a6537653635287a184a154715371632084a743a7a27352738173607287a175a1a471a371)) = box27686_10_gram676_run0 := by decide +kernel

private def box27686_10_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram676_run0.bind (run row27686Orientation.signs 19 0x8064649396838073637260727062763264a1a68176816081a6719671849096b863a864a5a685))).map Grid.toRows)
private def box27686_10_gram676_run32 : Option (Grid 12) := box27686_10_gram676_run32Rows.map Grid.ofRows
private theorem box27686_10_gram676_run32_eq : (box27686_10_gram676_run0.bind (run row27686Orientation.signs 19 0x8064649396838073637260727062763264a1a68176816081a6719671849096b863a864a5a685)) = box27686_10_gram676_run32 := by decide +kernel

private theorem box27686_10_gram676_run : box27686_10_gram675_left.bind (run row27686Orientation.signs 51 0x8064649396838073637260727062763264a1a68176816081a6719671849096b863a864a5a685637561759783857387a186714051a6217621984061a5817380735073a6537653635287a184a154715371632084a743a7a27352738173607287a175a1a471a371) = box27686_10_gram676_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x8064649396838073637260727062763264a1a68176816081a6719671849096b863a864a5a685637561759783857387a186714051a6217621984061a5817380735073a6537653635287a184a154715371632084a743a7a27352738173607287a175a1a471a371 box27686_10_gram676_run0_eq (box27686_10_gram676_run32_eq)

def box27686_10_gram676 : Tree 12 := .close 51 0x8064649396838073637260727062763264a1a68176816081a6719671849096b863a864a5a685637561759783857387a186714051a6217621984061a5817380735073a6537653635287a184a154715371632084a743a7a27352738173607287a175a1a471a371
private theorem box27686_10_gram676_checked : box27686_10_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram675_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram676_run (by decide +kernel)

private def box27686_10_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram675_right.bind (run row27686Orientation.signs 32 0x409664a5607264a1a6817681a67196718671762196b88675617597838573817387a1867185717621984061a581738073a6537653635287a184a153714031632084a743a752738173607287a175a154a1a471a371))).map Grid.toRows)
private def box27686_10_gram677_run0 : Option (Grid 12) := box27686_10_gram677_run0Rows.map Grid.ofRows
private theorem box27686_10_gram677_run0_eq : (box27686_10_gram675_right.bind (run row27686Orientation.signs 32 0x409664a5607264a1a6817681a67196718671762196b88675617597838573817387a1867185717621984061a581738073a6537653635287a184a153714031632084a743a752738173607287a175a154a1a471a371)) = box27686_10_gram677_run0 := by decide +kernel

private def box27686_10_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram677_run0.bind (run row27686Orientation.signs 10 0x409664a5607264a1a6817681a671967186717621))).map Grid.toRows)
private def box27686_10_gram677_run32 : Option (Grid 12) := box27686_10_gram677_run32Rows.map Grid.ofRows
private theorem box27686_10_gram677_run32_eq : (box27686_10_gram677_run0.bind (run row27686Orientation.signs 10 0x409664a5607264a1a6817681a671967186717621)) = box27686_10_gram677_run32 := by decide +kernel

private theorem box27686_10_gram677_run : box27686_10_gram675_right.bind (run row27686Orientation.signs 42 0x409664a5607264a1a6817681a67196718671762196b88675617597838573817387a1867185717621984061a581738073a6537653635287a184a153714031632084a743a752738173607287a175a154a1a471a371) = box27686_10_gram677_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409664a5607264a1a6817681a67196718671762196b88675617597838573817387a1867185717621984061a581738073a6537653635287a184a153714031632084a743a752738173607287a175a154a1a471a371 box27686_10_gram677_run0_eq (box27686_10_gram677_run32_eq)

def box27686_10_gram677 : Tree 12 := .close 42 0x409664a5607264a1a6817681a67196718671762196b88675617597838573817387a1867185717621984061a581738073a6537653635287a184a153714031632084a743a752738173607287a175a154a1a471a371
private theorem box27686_10_gram677_checked : box27686_10_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram675_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram677_run (by decide +kernel)

def box27686_10_gram675 : Tree 12 := .split 14 0x21303210817387a121303210817387a1213032102173537143717031 1 10 (100724403282854) box27686_10_gram676 box27686_10_gram677
private theorem box27686_10_gram675_checked : box27686_10_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram671_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram675_run box27686_10_gram675_left_eq box27686_10_gram675_right_eq box27686_10_gram676_checked box27686_10_gram677_checked

def box27686_10_gram671 : Tree 12 := .split 0 0x0 1 7 (-30660818386996) box27686_10_gram672 box27686_10_gram675
private theorem box27686_10_gram671_checked : box27686_10_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram665_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram671_run box27686_10_gram671_left_eq box27686_10_gram671_right_eq box27686_10_gram672_checked box27686_10_gram675_checked

def box27686_10_gram665 : Tree 12 := .split 2 0x75a154a1 3 7 (73581334389453) box27686_10_gram666 box27686_10_gram671
theorem box27686_10_gram665_checked : box27686_10_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram655_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram665_run box27686_10_gram665_left_eq box27686_10_gram665_right_eq box27686_10_gram666_checked box27686_10_gram671_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
