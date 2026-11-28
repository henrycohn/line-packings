module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram953_left.bind (run row27686Orientation.signs 3 0x927332707031))).map Grid.toRows)
private def box27686_18_gram954_run0 : Option (Grid 12) := box27686_18_gram954_run0Rows.map Grid.ofRows
private theorem box27686_18_gram954_run0_eq : (box27686_18_gram953_left.bind (run row27686Orientation.signs 3 0x927332707031)) = box27686_18_gram954_run0 := by decide +kernel

private theorem box27686_18_gram954_run : box27686_18_gram953_left.bind (run row27686Orientation.signs 3 0x927332707031) = box27686_18_gram954_run0 :=
  box27686_18_gram954_run0_eq

private def box27686_18_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram954_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram954_left : Option (Grid 12) := box27686_18_gram954_leftRows.map Grid.ofRows
private theorem box27686_18_gram954_left_eq : splitChild? row27686Orientation.signs box27686_18_gram954_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram954_left := by decide +kernel

private def box27686_18_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram954_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram954_right : Option (Grid 12) := box27686_18_gram954_rightRows.map Grid.ofRows
private theorem box27686_18_gram954_right_eq : splitChild? row27686Orientation.signs box27686_18_gram954_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram954_right := by decide +kernel

private def box27686_18_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram954_left.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b0988073b07287a1b781b2817081408184718271873190318490984082a7b297b197917481939783918381732173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b78140819731873190319840b184917481939783b18391838173807387a1a08140818471873184909840b39891748193b783978381738073984387a1408184718731917481939783817387a184a18731917481939783984387a184a191748493819397838473a273914387a143713270983043a78173a073807387a1a471a3717031))).map Grid.toRows)
private def box27686_18_gram955_run0 : Option (Grid 12) := box27686_18_gram955_run0Rows.map Grid.ofRows
private theorem box27686_18_gram955_run0_eq : (box27686_18_gram954_left.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b0988073b07287a1b781b2817081408184718271873190318490984082a7b297b197917481939783918381732173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b78140819731873190319840b184917481939783b18391838173807387a1a08140818471873184909840b39891748193b783978381738073984387a1408184718731917481939783817387a184a18731917481939783984387a184a191748493819397838473a273914387a143713270983043a78173a073807387a1a471a3717031)) = box27686_18_gram955_run0 := by decide +kernel

private def box27686_18_gram955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram955_run0.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b0988073b07287a1b781b2817081408184718271873190318490984082a7b297b197917481939783918381732173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b78140819731873190319840b184917481939783b18391838173807387a1a08140818471873184909840b39891748193b783978381738073984387a1408184718731))).map Grid.toRows)
private def box27686_18_gram955_run32 : Option (Grid 12) := box27686_18_gram955_run32Rows.map Grid.ofRows
private theorem box27686_18_gram955_run32_eq : (box27686_18_gram955_run0.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b0988073b07287a1b781b2817081408184718271873190318490984082a7b297b197917481939783918381732173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b78140819731873190319840b184917481939783b18391838173807387a1a08140818471873184909840b39891748193b783978381738073984387a1408184718731)) = box27686_18_gram955_run32 := by decide +kernel

private def box27686_18_gram955_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram955_run32.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b0988073b07287a1b781b2817081408184718271873190318490984082a7b297b197917481939783918381732173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b781))).map Grid.toRows)
private def box27686_18_gram955_run64 : Option (Grid 12) := box27686_18_gram955_run64Rows.map Grid.ofRows
private theorem box27686_18_gram955_run64_eq : (box27686_18_gram955_run32.bind (run row27686Orientation.signs 32 0xb490b48080b990b8b0988073b07287a1b781b2817081408184718271873190318490984082a7b297b197917481939783918381732173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b781)) = box27686_18_gram955_run64 := by decide +kernel

private def box27686_18_gram955_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram955_run64.bind (run row27686Orientation.signs 16 0xb490b48080b990b8b0988073b07287a1b781b281708140818471827187319031))).map Grid.toRows)
private def box27686_18_gram955_run96 : Option (Grid 12) := box27686_18_gram955_run96Rows.map Grid.ofRows
private theorem box27686_18_gram955_run96_eq : (box27686_18_gram955_run64.bind (run row27686Orientation.signs 16 0xb490b48080b990b8b0988073b07287a1b781b281708140818471827187319031)) = box27686_18_gram955_run96 := by decide +kernel

private theorem box27686_18_gram955_run : box27686_18_gram954_left.bind (run row27686Orientation.signs 112 0xb490b48080b990b8b0988073b07287a1b781b2817081408184718271873190318490984082a7b297b197917481939783918381732173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b78140819731873190319840b184917481939783b18391838173807387a1a08140818471873184909840b39891748193b783978381738073984387a1408184718731917481939783817387a184a18731917481939783984387a184a191748493819397838473a273914387a143713270983043a78173a073807387a1a471a3717031) = box27686_18_gram955_run96 :=
  run_from_eq row27686Orientation.signs 32 80 0xb490b48080b990b8b0988073b07287a1b781b2817081408184718271873190318490984082a7b297b197917481939783918381732173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b78140819731873190319840b184917481939783b18391838173807387a1a08140818471873184909840b39891748193b783978381738073984387a1408184718731917481939783817387a184a18731917481939783984387a184a191748493819397838473a273914387a143713270983043a78173a073807387a1a471a3717031 box27686_18_gram955_run0_eq (run_from_eq row27686Orientation.signs 32 48 0xb490b48080b990b8b0988073b07287a1b781b2817081408184718271873190318490984082a7b297b197917481939783918381732173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b78140819731873190319840b184917481939783b18391838173807387a1a08140818471873184909840b39891748193b783978381738073984387a1408184718731 box27686_18_gram955_run32_eq (run_from_eq row27686Orientation.signs 32 16 0xb490b48080b990b8b0988073b07287a1b781b2817081408184718271873190318490984082a7b297b197917481939783918381732173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b781 box27686_18_gram955_run64_eq (box27686_18_gram955_run96_eq)))

def box27686_18_gram955 : Tree 12 := .close 112 0xb490b48080b990b8b0988073b07287a1b781b2817081408184718271873190318490984082a7b297b197917481939783918381732173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b78140819731873190319840b184917481939783b18391838173807387a1a08140818471873184909840b39891748193b783978381738073984387a1408184718731917481939783817387a184a18731917481939783984387a184a191748493819397838473a273914387a143713270983043a78173a073807387a1a471a3717031
private theorem box27686_18_gram955_checked : box27686_18_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram954_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram955_run (by decide +kernel)

private def box27686_18_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram954_right.bind (run row27686Orientation.signs 3 0x637276517031))).map Grid.toRows)
private def box27686_18_gram956_run0 : Option (Grid 12) := box27686_18_gram956_run0Rows.map Grid.ofRows
private theorem box27686_18_gram956_run0_eq : (box27686_18_gram954_right.bind (run row27686Orientation.signs 3 0x637276517031)) = box27686_18_gram956_run0 := by decide +kernel

private theorem box27686_18_gram956_run : box27686_18_gram954_right.bind (run row27686Orientation.signs 3 0x637276517031) = box27686_18_gram956_run0 :=
  box27686_18_gram956_run0_eq

private def box27686_18_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram956_run0 0 0 1 10 (80811193547057) false).map Grid.toRows)
private def box27686_18_gram956_left : Option (Grid 12) := box27686_18_gram956_leftRows.map Grid.ofRows
private theorem box27686_18_gram956_left_eq : splitChild? row27686Orientation.signs box27686_18_gram956_run0 0 0 1 10 (80811193547057) false = box27686_18_gram956_left := by decide +kernel

private def box27686_18_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram956_run0 0 0 1 10 (80811193547057) true).map Grid.toRows)
private def box27686_18_gram956_right : Option (Grid 12) := box27686_18_gram956_rightRows.map Grid.ofRows
private theorem box27686_18_gram956_right_eq : splitChild? row27686Orientation.signs box27686_18_gram956_run0 0 0 1 10 (80811193547057) true = box27686_18_gram956_right := by decide +kernel

private def box27686_18_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram956_left.bind (run row27686Orientation.signs 5 0x765387a15471537175a1))).map Grid.toRows)
private def box27686_18_gram957_run0 : Option (Grid 12) := box27686_18_gram957_run0Rows.map Grid.ofRows
private theorem box27686_18_gram957_run0_eq : (box27686_18_gram956_left.bind (run row27686Orientation.signs 5 0x765387a15471537175a1)) = box27686_18_gram957_run0 := by decide +kernel

private theorem box27686_18_gram957_run : box27686_18_gram956_left.bind (run row27686Orientation.signs 5 0x765387a15471537175a1) = box27686_18_gram957_run0 :=
  box27686_18_gram957_run0_eq

private def box27686_18_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram957_run0 0 0 3 7 (94163367185730) false).map Grid.toRows)
private def box27686_18_gram957_left : Option (Grid 12) := box27686_18_gram957_leftRows.map Grid.ofRows
private theorem box27686_18_gram957_left_eq : splitChild? row27686Orientation.signs box27686_18_gram957_run0 0 0 3 7 (94163367185730) false = box27686_18_gram957_left := by decide +kernel

private def box27686_18_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram957_run0 0 0 3 7 (94163367185730) true).map Grid.toRows)
private def box27686_18_gram957_right : Option (Grid 12) := box27686_18_gram957_rightRows.map Grid.ofRows
private theorem box27686_18_gram957_right_eq : splitChild? row27686Orientation.signs box27686_18_gram957_run0 0 0 3 7 (94163367185730) true = box27686_18_gram957_right := by decide +kernel

private def box27686_18_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram957_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6617596718671762196b8617597839173817386717621983061759783807387a17621983061a5817321738073a6537653635287a132706320527381736072a371537170313270))).map Grid.toRows)
private def box27686_18_gram958_run0 : Option (Grid 12) := box27686_18_gram958_run0Rows.map Grid.ofRows
private theorem box27686_18_gram958_run0_eq : (box27686_18_gram957_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6617596718671762196b8617597839173817386717621983061759783807387a17621983061a5817321738073a6537653635287a132706320527381736072a371537170313270)) = box27686_18_gram958_run0 := by decide +kernel

private def box27686_18_gram958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram958_run0.bind (run row27686Orientation.signs 9 0x70627681608186b996b898b6617596718671))).map Grid.toRows)
private def box27686_18_gram958_run32 : Option (Grid 12) := box27686_18_gram958_run32Rows.map Grid.ofRows
private theorem box27686_18_gram958_run32_eq : (box27686_18_gram958_run0.bind (run row27686Orientation.signs 9 0x70627681608186b996b898b6617596718671)) = box27686_18_gram958_run32 := by decide +kernel

private theorem box27686_18_gram958_run : box27686_18_gram957_left.bind (run row27686Orientation.signs 41 0x70627681608186b996b898b6617596718671762196b8617597839173817386717621983061759783807387a17621983061a5817321738073a6537653635287a132706320527381736072a371537170313270) = box27686_18_gram958_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x70627681608186b996b898b6617596718671762196b8617597839173817386717621983061759783807387a17621983061a5817321738073a6537653635287a132706320527381736072a371537170313270 box27686_18_gram958_run0_eq (box27686_18_gram958_run32_eq)

def box27686_18_gram958 : Tree 12 := .close 41 0x70627681608186b996b898b6617596718671762196b8617597839173817386717621983061759783807387a17621983061a5817321738073a6537653635287a132706320527381736072a371537170313270
private theorem box27686_18_gram958_checked : box27686_18_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram957_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram958_run (by decide +kernel)

private def box27686_18_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram957_right.bind (run row27686Orientation.signs 20 0x84909830527381732173405150316370327063208473807350737653637260725371437170313270))).map Grid.toRows)
private def box27686_18_gram959_run0 : Option (Grid 12) := box27686_18_gram959_run0Rows.map Grid.ofRows
private theorem box27686_18_gram959_run0_eq : (box27686_18_gram957_right.bind (run row27686Orientation.signs 20 0x84909830527381732173405150316370327063208473807350737653637260725371437170313270)) = box27686_18_gram959_run0 := by decide +kernel

private theorem box27686_18_gram959_run : box27686_18_gram957_right.bind (run row27686Orientation.signs 20 0x84909830527381732173405150316370327063208473807350737653637260725371437170313270) = box27686_18_gram959_run0 :=
  box27686_18_gram959_run0_eq

private def box27686_18_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram959_run0 0 0 1 7 (-29066785530429) false).map Grid.toRows)
private def box27686_18_gram959_left : Option (Grid 12) := box27686_18_gram959_leftRows.map Grid.ofRows
private theorem box27686_18_gram959_left_eq : splitChild? row27686Orientation.signs box27686_18_gram959_run0 0 0 1 7 (-29066785530429) false = box27686_18_gram959_left := by decide +kernel

private def box27686_18_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram959_run0 0 0 1 7 (-29066785530429) true).map Grid.toRows)
private def box27686_18_gram959_right : Option (Grid 12) := box27686_18_gram959_rightRows.map Grid.ofRows
private theorem box27686_18_gram959_right_eq : splitChild? row27686Orientation.signs box27686_18_gram959_run0 0 0 1 7 (-29066785530429) true = box27686_18_gram959_right := by decide +kernel

private def box27686_18_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram959_left.bind (run row27686Orientation.signs 32 0x861086b996b8967561756084849381939783807398439672763287a184a1647163714371405195419731762192a063703270864043a764a561a561756084a9749174a9839783918381732173a07380735073a65376536453914364726072635287a175a184a142a1a4715471a37163715371a2717031))).map Grid.toRows)
private def box27686_18_gram960_run0 : Option (Grid 12) := box27686_18_gram960_run0Rows.map Grid.ofRows
private theorem box27686_18_gram960_run0_eq : (box27686_18_gram959_left.bind (run row27686Orientation.signs 32 0x861086b996b8967561756084849381939783807398439672763287a184a1647163714371405195419731762192a063703270864043a764a561a561756084a9749174a9839783918381732173a07380735073a65376536453914364726072635287a175a184a142a1a4715471a37163715371a2717031)) = box27686_18_gram960_run0 := by decide +kernel

private def box27686_18_gram960_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram960_run0.bind (run row27686Orientation.signs 27 0x861086b996b8967561756084849381939783807398439672763287a184a1647163714371405195419731762192a063703270864043a7))).map Grid.toRows)
private def box27686_18_gram960_run32 : Option (Grid 12) := box27686_18_gram960_run32Rows.map Grid.ofRows
private theorem box27686_18_gram960_run32_eq : (box27686_18_gram960_run0.bind (run row27686Orientation.signs 27 0x861086b996b8967561756084849381939783807398439672763287a184a1647163714371405195419731762192a063703270864043a7)) = box27686_18_gram960_run32 := by decide +kernel

private theorem box27686_18_gram960_run : box27686_18_gram959_left.bind (run row27686Orientation.signs 59 0x861086b996b8967561756084849381939783807398439672763287a184a1647163714371405195419731762192a063703270864043a764a561a561756084a9749174a9839783918381732173a07380735073a65376536453914364726072635287a175a184a142a1a4715471a37163715371a2717031) = box27686_18_gram960_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x861086b996b8967561756084849381939783807398439672763287a184a1647163714371405195419731762192a063703270864043a764a561a561756084a9749174a9839783918381732173a07380735073a65376536453914364726072635287a175a184a142a1a4715471a37163715371a2717031 box27686_18_gram960_run0_eq (box27686_18_gram960_run32_eq)

def box27686_18_gram960 : Tree 12 := .close 59 0x861086b996b8967561756084849381939783807398439672763287a184a1647163714371405195419731762192a063703270864043a764a561a561756084a9749174a9839783918381732173a07380735073a65376536453914364726072635287a175a184a142a1a4715471a37163715371a2717031
private theorem box27686_18_gram960_checked : box27686_18_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram959_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram960_run (by decide +kernel)

private def box27686_18_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram959_right.bind (run row27686Orientation.signs 32 0x98b696759783867195417621983096b861758673817321738073635287a1762121a03270983061a5527381732173a0738073a65376539143635287a175a15471a371637153714371a2717031))).map Grid.toRows)
private def box27686_18_gram961_run0 : Option (Grid 12) := box27686_18_gram961_run0Rows.map Grid.ofRows
private theorem box27686_18_gram961_run0_eq : (box27686_18_gram959_right.bind (run row27686Orientation.signs 32 0x98b696759783867195417621983096b861758673817321738073635287a1762121a03270983061a5527381732173a0738073a65376539143635287a175a15471a371637153714371a2717031)) = box27686_18_gram961_run0 := by decide +kernel

private def box27686_18_gram961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram961_run0.bind (run row27686Orientation.signs 6 0x98b696759783867195417621))).map Grid.toRows)
private def box27686_18_gram961_run32 : Option (Grid 12) := box27686_18_gram961_run32Rows.map Grid.ofRows
private theorem box27686_18_gram961_run32_eq : (box27686_18_gram961_run0.bind (run row27686Orientation.signs 6 0x98b696759783867195417621)) = box27686_18_gram961_run32 := by decide +kernel

private theorem box27686_18_gram961_run : box27686_18_gram959_right.bind (run row27686Orientation.signs 38 0x98b696759783867195417621983096b861758673817321738073635287a1762121a03270983061a5527381732173a0738073a65376539143635287a175a15471a371637153714371a2717031) = box27686_18_gram961_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b696759783867195417621983096b861758673817321738073635287a1762121a03270983061a5527381732173a0738073a65376539143635287a175a15471a371637153714371a2717031 box27686_18_gram961_run0_eq (box27686_18_gram961_run32_eq)

def box27686_18_gram961 : Tree 12 := .close 38 0x98b696759783867195417621983096b861758673817321738073635287a1762121a03270983061a5527381732173a0738073a65376539143635287a175a15471a371637153714371a2717031
private theorem box27686_18_gram961_checked : box27686_18_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram959_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram961_run (by decide +kernel)

def box27686_18_gram959 : Tree 12 := .split 20 0x84909830527381732173405150316370327063208473807350737653637260725371437170313270 1 7 (-29066785530429) box27686_18_gram960 box27686_18_gram961
private theorem box27686_18_gram959_checked : box27686_18_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram957_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram959_run box27686_18_gram959_left_eq box27686_18_gram959_right_eq box27686_18_gram960_checked box27686_18_gram961_checked

def box27686_18_gram957 : Tree 12 := .split 5 0x765387a15471537175a1 3 7 (94163367185730) box27686_18_gram958 box27686_18_gram959
private theorem box27686_18_gram957_checked : box27686_18_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram956_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram957_run box27686_18_gram957_left_eq box27686_18_gram957_right_eq box27686_18_gram958_checked box27686_18_gram959_checked

private def box27686_18_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram956_right.bind (run row27686Orientation.signs 5 0x76535471537175a1a471))).map Grid.toRows)
private def box27686_18_gram962_run0 : Option (Grid 12) := box27686_18_gram962_run0Rows.map Grid.ofRows
private theorem box27686_18_gram962_run0_eq : (box27686_18_gram956_right.bind (run row27686Orientation.signs 5 0x76535471537175a1a471)) = box27686_18_gram962_run0 := by decide +kernel

private theorem box27686_18_gram962_run : box27686_18_gram956_right.bind (run row27686Orientation.signs 5 0x76535471537175a1a471) = box27686_18_gram962_run0 :=
  box27686_18_gram962_run0_eq

private def box27686_18_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram962_run0 0 0 3 7 (94163367185730) false).map Grid.toRows)
private def box27686_18_gram962_left : Option (Grid 12) := box27686_18_gram962_leftRows.map Grid.ofRows
private theorem box27686_18_gram962_left_eq : splitChild? row27686Orientation.signs box27686_18_gram962_run0 0 0 3 7 (94163367185730) false = box27686_18_gram962_left := by decide +kernel

private def box27686_18_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram962_run0 0 0 3 7 (94163367185730) true).map Grid.toRows)
private def box27686_18_gram962_right : Option (Grid 12) := box27686_18_gram962_rightRows.map Grid.ofRows
private theorem box27686_18_gram962_right_eq : splitChild? row27686Orientation.signs box27686_18_gram962_run0 0 0 3 7 (94163367185730) true = box27686_18_gram962_right := by decide +kernel

private def box27686_18_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram962_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758273967186717621983096b88675617597838573807387a1867195417621983061a5817321738073a65376539143635287a13270632043a752736072a371537170313270))).map Grid.toRows)
private def box27686_18_gram963_run0 : Option (Grid 12) := box27686_18_gram963_run0Rows.map Grid.ofRows
private theorem box27686_18_gram963_run0_eq : (box27686_18_gram962_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758273967186717621983096b88675617597838573807387a1867195417621983061a5817321738073a65376539143635287a13270632043a752736072a371537170313270)) = box27686_18_gram963_run0 := by decide +kernel

private def box27686_18_gram963_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram963_run0.bind (run row27686Orientation.signs 8 0x826186b996b898b69675617582739671))).map Grid.toRows)
private def box27686_18_gram963_run32 : Option (Grid 12) := box27686_18_gram963_run32Rows.map Grid.ofRows
private theorem box27686_18_gram963_run32_eq : (box27686_18_gram963_run0.bind (run row27686Orientation.signs 8 0x826186b996b898b69675617582739671)) = box27686_18_gram963_run32 := by decide +kernel

private theorem box27686_18_gram963_run : box27686_18_gram962_left.bind (run row27686Orientation.signs 40 0x826186b996b898b6967561758273967186717621983096b88675617597838573807387a1867195417621983061a5817321738073a65376539143635287a13270632043a752736072a371537170313270) = box27686_18_gram963_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x826186b996b898b6967561758273967186717621983096b88675617597838573807387a1867195417621983061a5817321738073a65376539143635287a13270632043a752736072a371537170313270 box27686_18_gram963_run0_eq (box27686_18_gram963_run32_eq)

def box27686_18_gram963 : Tree 12 := .close 40 0x826186b996b898b6967561758273967186717621983096b88675617597838573807387a1867195417621983061a5817321738073a65376539143635287a13270632043a752736072a371537170313270
private theorem box27686_18_gram963_checked : box27686_18_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram962_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram963_run (by decide +kernel)

private def box27686_18_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram962_right.bind (run row27686Orientation.signs 15 0x8173807387a1632052738173217387a14051503132705073607253717031))).map Grid.toRows)
private def box27686_18_gram964_run0 : Option (Grid 12) := box27686_18_gram964_run0Rows.map Grid.ofRows
private theorem box27686_18_gram964_run0_eq : (box27686_18_gram962_right.bind (run row27686Orientation.signs 15 0x8173807387a1632052738173217387a14051503132705073607253717031)) = box27686_18_gram964_run0 := by decide +kernel

private theorem box27686_18_gram964_run : box27686_18_gram962_right.bind (run row27686Orientation.signs 15 0x8173807387a1632052738173217387a14051503132705073607253717031) = box27686_18_gram964_run0 :=
  box27686_18_gram964_run0_eq

private def box27686_18_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram964_run0 0 0 1 7 (-29066785530429) false).map Grid.toRows)
private def box27686_18_gram964_left : Option (Grid 12) := box27686_18_gram964_leftRows.map Grid.ofRows
private theorem box27686_18_gram964_left_eq : splitChild? row27686Orientation.signs box27686_18_gram964_run0 0 0 1 7 (-29066785530429) false = box27686_18_gram964_left := by decide +kernel

private def box27686_18_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram964_run0 0 0 1 7 (-29066785530429) true).map Grid.toRows)
private def box27686_18_gram964_right : Option (Grid 12) := box27686_18_gram964_rightRows.map Grid.ofRows
private theorem box27686_18_gram964_right_eq : splitChild? row27686Orientation.signs box27686_18_gram964_run0 0 0 1 7 (-29066785530429) true = box27686_18_gram964_right := by decide +kernel

private def box27686_18_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram964_left.bind (run row27686Orientation.signs 32 0x86b996b89675867585739753984387a186715371437195418541762184a021a043a761a5917497838173a0738073a65376539143a072635287a175a1a4715471a37153714371a271703184909830))).map Grid.toRows)
private def box27686_18_gram965_run0 : Option (Grid 12) := box27686_18_gram965_run0Rows.map Grid.ofRows
private theorem box27686_18_gram965_run0_eq : (box27686_18_gram964_left.bind (run row27686Orientation.signs 32 0x86b996b89675867585739753984387a186715371437195418541762184a021a043a761a5917497838173a0738073a65376539143a072635287a175a1a4715471a37153714371a271703184909830)) = box27686_18_gram965_run0 := by decide +kernel

private def box27686_18_gram965_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram965_run0.bind (run row27686Orientation.signs 7 0x86b996b896758675857397539843))).map Grid.toRows)
private def box27686_18_gram965_run32 : Option (Grid 12) := box27686_18_gram965_run32Rows.map Grid.ofRows
private theorem box27686_18_gram965_run32_eq : (box27686_18_gram965_run0.bind (run row27686Orientation.signs 7 0x86b996b896758675857397539843)) = box27686_18_gram965_run32 := by decide +kernel

private theorem box27686_18_gram965_run : box27686_18_gram964_left.bind (run row27686Orientation.signs 39 0x86b996b89675867585739753984387a186715371437195418541762184a021a043a761a5917497838173a0738073a65376539143a072635287a175a1a4715471a37153714371a271703184909830) = box27686_18_gram965_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b89675867585739753984387a186715371437195418541762184a021a043a761a5917497838173a0738073a65376539143a072635287a175a1a4715471a37153714371a271703184909830 box27686_18_gram965_run0_eq (box27686_18_gram965_run32_eq)

def box27686_18_gram965 : Tree 12 := .close 39 0x86b996b89675867585739753984387a186715371437195418541762184a021a043a761a5917497838173a0738073a65376539143a072635287a175a1a4715471a37153714371a271703184909830
private theorem box27686_18_gram965_checked : box27686_18_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram964_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram965_run (by decide +kernel)

private def box27686_18_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram964_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675867561759783867385738173807387a1637153719541762121a0983061a581732173a0738073a65376539143a072635287a175a15471a37153714371a2717031))).map Grid.toRows)
private def box27686_18_gram966_run0 : Option (Grid 12) := box27686_18_gram966_run0Rows.map Grid.ofRows
private theorem box27686_18_gram966_run0_eq : (box27686_18_gram964_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675867561759783867385738173807387a1637153719541762121a0983061a581732173a0738073a65376539143a072635287a175a15471a37153714371a2717031)) = box27686_18_gram966_run0 := by decide +kernel

private def box27686_18_gram966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram966_run0.bind (run row27686Orientation.signs 6 0x70627681608186b996b89675))).map Grid.toRows)
private def box27686_18_gram966_run32 : Option (Grid 12) := box27686_18_gram966_run32Rows.map Grid.ofRows
private theorem box27686_18_gram966_run32_eq : (box27686_18_gram966_run0.bind (run row27686Orientation.signs 6 0x70627681608186b996b89675)) = box27686_18_gram966_run32 := by decide +kernel

private theorem box27686_18_gram966_run : box27686_18_gram964_right.bind (run row27686Orientation.signs 38 0x70627681608186b996b89675867561759783867385738173807387a1637153719541762121a0983061a581732173a0738073a65376539143a072635287a175a15471a37153714371a2717031) = box27686_18_gram966_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x70627681608186b996b89675867561759783867385738173807387a1637153719541762121a0983061a581732173a0738073a65376539143a072635287a175a15471a37153714371a2717031 box27686_18_gram966_run0_eq (box27686_18_gram966_run32_eq)

def box27686_18_gram966 : Tree 12 := .close 38 0x70627681608186b996b89675867561759783867385738173807387a1637153719541762121a0983061a581732173a0738073a65376539143a072635287a175a15471a37153714371a2717031
private theorem box27686_18_gram966_checked : box27686_18_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram964_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram966_run (by decide +kernel)

def box27686_18_gram964 : Tree 12 := .split 15 0x8173807387a1632052738173217387a14051503132705073607253717031 1 7 (-29066785530429) box27686_18_gram965 box27686_18_gram966
private theorem box27686_18_gram964_checked : box27686_18_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram962_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram964_run box27686_18_gram964_left_eq box27686_18_gram964_right_eq box27686_18_gram965_checked box27686_18_gram966_checked

def box27686_18_gram962 : Tree 12 := .split 5 0x76535471537175a1a471 3 7 (94163367185730) box27686_18_gram963 box27686_18_gram964
private theorem box27686_18_gram962_checked : box27686_18_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram956_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram962_run box27686_18_gram962_left_eq box27686_18_gram962_right_eq box27686_18_gram963_checked box27686_18_gram964_checked

def box27686_18_gram956 : Tree 12 := .split 3 0x637276517031 1 10 (80811193547057) box27686_18_gram957 box27686_18_gram962
private theorem box27686_18_gram956_checked : box27686_18_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram954_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram956_run box27686_18_gram956_left_eq box27686_18_gram956_right_eq box27686_18_gram957_checked box27686_18_gram962_checked

def box27686_18_gram954 : Tree 12 := .split 3 0x927332707031 1 7 (-34816164198943) box27686_18_gram955 box27686_18_gram956
theorem box27686_18_gram954_checked : box27686_18_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram953_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram954_run box27686_18_gram954_left_eq box27686_18_gram954_right_eq box27686_18_gram955_checked box27686_18_gram956_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
