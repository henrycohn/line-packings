module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram951_left.bind (run row27686Orientation.signs 6 0x6320607287a175a154a1a471))).map Grid.toRows)
private def box27686_9_gram952_run0 : Option (Grid 12) := box27686_9_gram952_run0Rows.map Grid.ofRows
private theorem box27686_9_gram952_run0_eq : (box27686_9_gram951_left.bind (run row27686Orientation.signs 6 0x6320607287a175a154a1a471)) = box27686_9_gram952_run0 := by decide +kernel

private theorem box27686_9_gram952_run : box27686_9_gram951_left.bind (run row27686Orientation.signs 6 0x6320607287a175a154a1a471) = box27686_9_gram952_run0 :=
  box27686_9_gram952_run0_eq

private def box27686_9_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram952_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram952_left : Option (Grid 12) := box27686_9_gram952_leftRows.map Grid.ofRows
private theorem box27686_9_gram952_left_eq : splitChild? row27686Orientation.signs box27686_9_gram952_run0 0 0 3 7 (73244783899034) false = box27686_9_gram952_left := by decide +kernel

private def box27686_9_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram952_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram952_right : Option (Grid 12) := box27686_9_gram952_rightRows.map Grid.ofRows
private theorem box27686_9_gram952_right_eq : splitChild? row27686Orientation.signs box27686_9_gram952_run0 0 0 3 7 (73244783899034) true = box27686_9_gram952_right := by decide +kernel

private def box27686_9_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram952_left.bind (run row27686Orientation.signs 32 0x61a57653a621321061a5a62161a5a62161a5a62161a5a273a6536352213032105273213063203210a9742173607297402130321043a721737653a37153717031))).map Grid.toRows)
private def box27686_9_gram953_run0 : Option (Grid 12) := box27686_9_gram953_run0Rows.map Grid.ofRows
private theorem box27686_9_gram953_run0_eq : (box27686_9_gram952_left.bind (run row27686Orientation.signs 32 0x61a57653a621321061a5a62161a5a62161a5a62161a5a273a6536352213032105273213063203210a9742173607297402130321043a721737653a37153717031)) = box27686_9_gram953_run0 := by decide +kernel

private theorem box27686_9_gram953_run : box27686_9_gram952_left.bind (run row27686Orientation.signs 32 0x61a57653a621321061a5a62161a5a62161a5a62161a5a273a6536352213032105273213063203210a9742173607297402130321043a721737653a37153717031) = box27686_9_gram953_run0 :=
  box27686_9_gram953_run0_eq

private def box27686_9_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram953_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram953_left : Option (Grid 12) := box27686_9_gram953_leftRows.map Grid.ofRows
private theorem box27686_9_gram953_left_eq : splitChild? row27686Orientation.signs box27686_9_gram953_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram953_left := by decide +kernel

private def box27686_9_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram953_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram953_right : Option (Grid 12) := box27686_9_gram953_rightRows.map Grid.ofRows
private theorem box27686_9_gram953_right_eq : splitChild? row27686Orientation.signs box27686_9_gram953_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram953_right := by decide +kernel

private def box27686_9_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram953_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a5637585a375a38573a382a671826185418490984086b996b898b696718671762198a084a0a980a94098b66175827381732173807396718671973140317621321084a7617587a3a2732173a0739143a07275a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_9_gram954_run0 : Option (Grid 12) := box27686_9_gram954_run0Rows.map Grid.ofRows
private theorem box27686_9_gram954_run0_eq : (box27686_9_gram953_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a5637585a375a38573a382a671826185418490984086b996b898b696718671762198a084a0a980a94098b66175827381732173807396718671973140317621321084a7617587a3a2732173a0739143a07275a1a4715471a3715371437170317621)) = box27686_9_gram954_run0 := by decide +kernel

private def box27686_9_gram954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram954_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b686a5637585a375a38573a382a671826185418490984086b996b898b6967186717621))).map Grid.toRows)
private def box27686_9_gram954_run32 : Option (Grid 12) := box27686_9_gram954_run32Rows.map Grid.ofRows
private theorem box27686_9_gram954_run32_eq : (box27686_9_gram954_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b686a5637585a375a38573a382a671826185418490984086b996b898b6967186717621)) = box27686_9_gram954_run32 := by decide +kernel

private theorem box27686_9_gram954_run : box27686_9_gram953_left.bind (run row27686Orientation.signs 53 0x63b996b8b39898b686a5637585a375a38573a382a671826185418490984086b996b898b696718671762198a084a0a980a94098b66175827381732173807396718671973140317621321084a7617587a3a2732173a0739143a07275a1a4715471a3715371437170317621) = box27686_9_gram954_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b686a5637585a375a38573a382a671826185418490984086b996b898b696718671762198a084a0a980a94098b66175827381732173807396718671973140317621321084a7617587a3a2732173a0739143a07275a1a4715471a3715371437170317621 box27686_9_gram954_run0_eq (box27686_9_gram954_run32_eq)

def box27686_9_gram954 : Tree 12 := .close 53 0x63b996b8b39898b686a5637585a375a38573a382a671826185418490984086b996b898b696718671762198a084a0a980a94098b66175827381732173807396718671973140317621321084a7617587a3a2732173a0739143a07275a1a4715471a3715371437170317621
private theorem box27686_9_gram954_checked : box27686_9_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram953_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram954_run (by decide +kernel)

private def box27686_9_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram953_right.bind (run row27686Orientation.signs 32 0x86a5a695a965a97497a396a395a385a3a6938573a9639753a6539543a382a372637153718261a64176216490a94096402130321086b963b996b8b39843a798b66475617575a3a2738173a073a382a372a072873286718261403176216021984096402130321084a743a764a561a587a382a3a27381738073a382a3728732a6716471826195417621602121303210617582a3a273827381738671403176212130321043a7617587a3217387a175a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_9_gram955_run0 : Option (Grid 12) := box27686_9_gram955_run0Rows.map Grid.ofRows
private theorem box27686_9_gram955_run0_eq : (box27686_9_gram953_right.bind (run row27686Orientation.signs 32 0x86a5a695a965a97497a396a395a385a3a6938573a9639753a6539543a382a372637153718261a64176216490a94096402130321086b963b996b8b39843a798b66475617575a3a2738173a073a382a372a072873286718261403176216021984096402130321084a743a764a561a587a382a3a27381738073a382a3728732a6716471826195417621602121303210617582a3a273827381738671403176212130321043a7617587a3217387a175a1a4715471a3715371437170317621)) = box27686_9_gram955_run0 := by decide +kernel

private def box27686_9_gram955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram955_run0.bind (run row27686Orientation.signs 32 0x86a5a695a965a97497a396a395a385a3a6938573a9639753a6539543a382a372637153718261a64176216490a94096402130321086b963b996b8b39843a798b66475617575a3a2738173a073a382a372a072873286718261403176216021984096402130321084a743a764a561a587a382a3a27381738073a382a372))).map Grid.toRows)
private def box27686_9_gram955_run32 : Option (Grid 12) := box27686_9_gram955_run32Rows.map Grid.ofRows
private theorem box27686_9_gram955_run32_eq : (box27686_9_gram955_run0.bind (run row27686Orientation.signs 32 0x86a5a695a965a97497a396a395a385a3a6938573a9639753a6539543a382a372637153718261a64176216490a94096402130321086b963b996b8b39843a798b66475617575a3a2738173a073a382a372a072873286718261403176216021984096402130321084a743a764a561a587a382a3a27381738073a382a372)) = box27686_9_gram955_run32 := by decide +kernel

private def box27686_9_gram955_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram955_run32.bind (run row27686Orientation.signs 30 0x86a5a695a965a97497a396a395a385a3a6938573a9639753a6539543a382a372637153718261a64176216490a94096402130321086b963b996b8b398))).map Grid.toRows)
private def box27686_9_gram955_run64 : Option (Grid 12) := box27686_9_gram955_run64Rows.map Grid.ofRows
private theorem box27686_9_gram955_run64_eq : (box27686_9_gram955_run32.bind (run row27686Orientation.signs 30 0x86a5a695a965a97497a396a395a385a3a6938573a9639753a6539543a382a372637153718261a64176216490a94096402130321086b963b996b8b398)) = box27686_9_gram955_run64 := by decide +kernel

private theorem box27686_9_gram955_run : box27686_9_gram953_right.bind (run row27686Orientation.signs 94 0x86a5a695a965a97497a396a395a385a3a6938573a9639753a6539543a382a372637153718261a64176216490a94096402130321086b963b996b8b39843a798b66475617575a3a2738173a073a382a372a072873286718261403176216021984096402130321084a743a764a561a587a382a3a27381738073a382a3728732a6716471826195417621602121303210617582a3a273827381738671403176212130321043a7617587a3217387a175a1a4715471a3715371437170317621) = box27686_9_gram955_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x86a5a695a965a97497a396a395a385a3a6938573a9639753a6539543a382a372637153718261a64176216490a94096402130321086b963b996b8b39843a798b66475617575a3a2738173a073a382a372a072873286718261403176216021984096402130321084a743a764a561a587a382a3a27381738073a382a3728732a6716471826195417621602121303210617582a3a273827381738671403176212130321043a7617587a3217387a175a1a4715471a3715371437170317621 box27686_9_gram955_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x86a5a695a965a97497a396a395a385a3a6938573a9639753a6539543a382a372637153718261a64176216490a94096402130321086b963b996b8b39843a798b66475617575a3a2738173a073a382a372a072873286718261403176216021984096402130321084a743a764a561a587a382a3a27381738073a382a372 box27686_9_gram955_run32_eq (box27686_9_gram955_run64_eq))

def box27686_9_gram955 : Tree 12 := .close 94 0x86a5a695a965a97497a396a395a385a3a6938573a9639753a6539543a382a372637153718261a64176216490a94096402130321086b963b996b8b39843a798b66475617575a3a2738173a073a382a372a072873286718261403176216021984096402130321084a743a764a561a587a382a3a27381738073a382a3728732a6716471826195417621602121303210617582a3a273827381738671403176212130321043a7617587a3217387a175a1a4715471a3715371437170317621
private theorem box27686_9_gram955_checked : box27686_9_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram953_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram955_run (by decide +kernel)

def box27686_9_gram953 : Tree 12 := .split 32 0x61a57653a621321061a5a62161a5a62161a5a62161a5a273a6536352213032105273213063203210a9742173607297402130321043a721737653a37153717031 1 7 (-30143445767528) box27686_9_gram954 box27686_9_gram955
private theorem box27686_9_gram953_checked : box27686_9_gram953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram952_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram953_run box27686_9_gram953_left_eq box27686_9_gram953_right_eq box27686_9_gram954_checked box27686_9_gram955_checked

private def box27686_9_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram952_right.bind (run row27686Orientation.signs 7 0x213032102130321043a72173a371))).map Grid.toRows)
private def box27686_9_gram956_run0 : Option (Grid 12) := box27686_9_gram956_run0Rows.map Grid.ofRows
private theorem box27686_9_gram956_run0_eq : (box27686_9_gram952_right.bind (run row27686Orientation.signs 7 0x213032102130321043a72173a371)) = box27686_9_gram956_run0 := by decide +kernel

private theorem box27686_9_gram956_run : box27686_9_gram952_right.bind (run row27686Orientation.signs 7 0x213032102130321043a72173a371) = box27686_9_gram956_run0 :=
  box27686_9_gram956_run0_eq

private def box27686_9_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram956_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram956_left : Option (Grid 12) := box27686_9_gram956_leftRows.map Grid.ofRows
private theorem box27686_9_gram956_left_eq : splitChild? row27686Orientation.signs box27686_9_gram956_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram956_left := by decide +kernel

private def box27686_9_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram956_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram956_right : Option (Grid 12) := box27686_9_gram956_rightRows.map Grid.ofRows
private theorem box27686_9_gram956_right_eq : splitChild? row27686Orientation.signs box27686_9_gram956_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram956_right := by decide +kernel

private def box27686_9_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram956_left.bind (run row27686Orientation.signs 8 0x403132709143a0726072537143717031))).map Grid.toRows)
private def box27686_9_gram957_run0 : Option (Grid 12) := box27686_9_gram957_run0Rows.map Grid.ofRows
private theorem box27686_9_gram957_run0_eq : (box27686_9_gram956_left.bind (run row27686Orientation.signs 8 0x403132709143a0726072537143717031)) = box27686_9_gram957_run0 := by decide +kernel

private theorem box27686_9_gram957_run : box27686_9_gram956_left.bind (run row27686Orientation.signs 8 0x403132709143a0726072537143717031) = box27686_9_gram957_run0 :=
  box27686_9_gram957_run0_eq

private def box27686_9_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram957_run0 0 0 1 10 (123738974783873) false).map Grid.toRows)
private def box27686_9_gram957_left : Option (Grid 12) := box27686_9_gram957_leftRows.map Grid.ofRows
private theorem box27686_9_gram957_left_eq : splitChild? row27686Orientation.signs box27686_9_gram957_run0 0 0 1 10 (123738974783873) false = box27686_9_gram957_left := by decide +kernel

private def box27686_9_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram957_run0 0 0 1 10 (123738974783873) true).map Grid.toRows)
private def box27686_9_gram957_right : Option (Grid 12) := box27686_9_gram957_rightRows.map Grid.ofRows
private theorem box27686_9_gram957_right_eq : splitChild? row27686Orientation.signs box27686_9_gram957_run0 0 0 1 10 (123738974783873) true = box27686_9_gram957_right := by decide +kernel

private def box27686_9_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram957_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a196718671957184717621984096b861a598a38193978387a184a1705195415031a6218621a940984061a584938193a983a27382732173807350739753a6537653954391436352547153719541403198a084a032a0a94084a743a787a3a2735273a073807387a175a1a471a3716320))).map Grid.toRows)
private def box27686_9_gram958_run0 : Option (Grid 12) := box27686_9_gram958_run0Rows.map Grid.ofRows
private theorem box27686_9_gram958_run0_eq : (box27686_9_gram957_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a196718671957184717621984096b861a598a38193978387a184a1705195415031a6218621a940984061a584938193a983a27382732173807350739753a6537653954391436352547153719541403198a084a032a0a94084a743a787a3a2735273a073807387a175a1a471a3716320)) = box27686_9_gram958_run0 := by decide +kernel

private def box27686_9_gram958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram958_run0.bind (run row27686Orientation.signs 29 0x409898b696759783807387a196718671957184717621984096b861a598a38193978387a184a1705195415031a6218621a940984061a584938193))).map Grid.toRows)
private def box27686_9_gram958_run32 : Option (Grid 12) := box27686_9_gram958_run32Rows.map Grid.ofRows
private theorem box27686_9_gram958_run32_eq : (box27686_9_gram958_run0.bind (run row27686Orientation.signs 29 0x409898b696759783807387a196718671957184717621984096b861a598a38193978387a184a1705195415031a6218621a940984061a584938193)) = box27686_9_gram958_run32 := by decide +kernel

private theorem box27686_9_gram958_run : box27686_9_gram957_left.bind (run row27686Orientation.signs 61 0x409898b696759783807387a196718671957184717621984096b861a598a38193978387a184a1705195415031a6218621a940984061a584938193a983a27382732173807350739753a6537653954391436352547153719541403198a084a032a0a94084a743a787a3a2735273a073807387a175a1a471a3716320) = box27686_9_gram958_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x409898b696759783807387a196718671957184717621984096b861a598a38193978387a184a1705195415031a6218621a940984061a584938193a983a27382732173807350739753a6537653954391436352547153719541403198a084a032a0a94084a743a787a3a2735273a073807387a175a1a471a3716320 box27686_9_gram958_run0_eq (box27686_9_gram958_run32_eq)

def box27686_9_gram958 : Tree 12 := .close 61 0x409898b696759783807387a196718671957184717621984096b861a598a38193978387a184a1705195415031a6218621a940984061a584938193a983a27382732173807350739753a6537653954391436352547153719541403198a084a032a0a94084a743a787a3a2735273a073807387a175a1a471a3716320
private theorem box27686_9_gram958_checked : box27686_9_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram957_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram958_run (by decide +kernel)

private def box27686_9_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram957_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175967195718621762198a082a721a761a582738173217380739753a65376539543635287a15371954132a0a94087a3a2735273a07375a154a1a471a3716320))).map Grid.toRows)
private def box27686_9_gram959_run0 : Option (Grid 12) := box27686_9_gram959_run0Rows.map Grid.ofRows
private theorem box27686_9_gram959_run0_eq : (box27686_9_gram957_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175967195718621762198a082a721a761a582738173217380739753a65376539543635287a15371954132a0a94087a3a2735273a07375a154a1a471a3716320)) = box27686_9_gram959_run0 := by decide +kernel

private def box27686_9_gram959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram959_run0.bind (run row27686Orientation.signs 5 0x826186b996b898b69675))).map Grid.toRows)
private def box27686_9_gram959_run32 : Option (Grid 12) := box27686_9_gram959_run32Rows.map Grid.ofRows
private theorem box27686_9_gram959_run32_eq : (box27686_9_gram959_run0.bind (run row27686Orientation.signs 5 0x826186b996b898b69675)) = box27686_9_gram959_run32 := by decide +kernel

private theorem box27686_9_gram959_run : box27686_9_gram957_right.bind (run row27686Orientation.signs 37 0x826186b996b898b696756175967195718621762198a082a721a761a582738173217380739753a65376539543635287a15371954132a0a94087a3a2735273a07375a154a1a471a3716320) = box27686_9_gram959_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826186b996b898b696756175967195718621762198a082a721a761a582738173217380739753a65376539543635287a15371954132a0a94087a3a2735273a07375a154a1a471a3716320 box27686_9_gram959_run0_eq (box27686_9_gram959_run32_eq)

def box27686_9_gram959 : Tree 12 := .close 37 0x826186b996b898b696756175967195718621762198a082a721a761a582738173217380739753a65376539543635287a15371954132a0a94087a3a2735273a07375a154a1a471a3716320
private theorem box27686_9_gram959_checked : box27686_9_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram957_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram959_run (by decide +kernel)

def box27686_9_gram957 : Tree 12 := .split 8 0x403132709143a0726072537143717031 1 10 (123738974783873) box27686_9_gram958 box27686_9_gram959
private theorem box27686_9_gram957_checked : box27686_9_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram956_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram957_run box27686_9_gram957_left_eq box27686_9_gram957_right_eq box27686_9_gram958_checked box27686_9_gram959_checked

private def box27686_9_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram956_right.bind (run row27686Orientation.signs 32 0x762121306175762132a061a5a273a62197402130321061a5a273827381738073a65376539143a07263525371403121306320321043a787a3a27352732173a073607287a175a15471a3715371437176517031))).map Grid.toRows)
private def box27686_9_gram960_run0 : Option (Grid 12) := box27686_9_gram960_run0Rows.map Grid.ofRows
private theorem box27686_9_gram960_run0_eq : (box27686_9_gram956_right.bind (run row27686Orientation.signs 32 0x762121306175762132a061a5a273a62197402130321061a5a273827381738073a65376539143a07263525371403121306320321043a787a3a27352732173a073607287a175a15471a3715371437176517031)) = box27686_9_gram960_run0 := by decide +kernel

private def box27686_9_gram960_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram960_run0.bind (run row27686Orientation.signs 9 0x762121306175762132a061a5a273a6219740))).map Grid.toRows)
private def box27686_9_gram960_run32 : Option (Grid 12) := box27686_9_gram960_run32Rows.map Grid.ofRows
private theorem box27686_9_gram960_run32_eq : (box27686_9_gram960_run0.bind (run row27686Orientation.signs 9 0x762121306175762132a061a5a273a6219740)) = box27686_9_gram960_run32 := by decide +kernel

private theorem box27686_9_gram960_run : box27686_9_gram956_right.bind (run row27686Orientation.signs 41 0x762121306175762132a061a5a273a62197402130321061a5a273827381738073a65376539143a07263525371403121306320321043a787a3a27352732173a073607287a175a15471a3715371437176517031) = box27686_9_gram960_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x762121306175762132a061a5a273a62197402130321061a5a273827381738073a65376539143a07263525371403121306320321043a787a3a27352732173a073607287a175a15471a3715371437176517031 box27686_9_gram960_run0_eq (box27686_9_gram960_run32_eq)

private def box27686_9_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram960_run32 0 0 1 10 (123738974783873) false).map Grid.toRows)
private def box27686_9_gram960_left : Option (Grid 12) := box27686_9_gram960_leftRows.map Grid.ofRows
private theorem box27686_9_gram960_left_eq : splitChild? row27686Orientation.signs box27686_9_gram960_run32 0 0 1 10 (123738974783873) false = box27686_9_gram960_left := by decide +kernel

private def box27686_9_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram960_run32 0 0 1 10 (123738974783873) true).map Grid.toRows)
private def box27686_9_gram960_right : Option (Grid 12) := box27686_9_gram960_rightRows.map Grid.ofRows
private theorem box27686_9_gram960_right_eq : splitChild? row27686Orientation.signs box27686_9_gram960_run32 0 0 1 10 (123738974783873) true = box27686_9_gram960_right := by decide +kernel

private def box27686_9_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram960_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69675975396718671637153719541984084a7617587a381738073975387a175a154a1a371))).map Grid.toRows)
private def box27686_9_gram961_run0 : Option (Grid 12) := box27686_9_gram961_run0Rows.map Grid.ofRows
private theorem box27686_9_gram961_run0_eq : (box27686_9_gram960_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69675975396718671637153719541984084a7617587a381738073975387a175a154a1a371)) = box27686_9_gram961_run0 := by decide +kernel

private theorem box27686_9_gram961_run : box27686_9_gram960_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69675975396718671637153719541984084a7617587a381738073975387a175a154a1a371) = box27686_9_gram961_run0 :=
  box27686_9_gram961_run0_eq

def box27686_9_gram961 : Tree 12 := .close 22 0x63b996b8b39898b69675975396718671637153719541984084a7617587a381738073975387a175a154a1a371
private theorem box27686_9_gram961_checked : box27686_9_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram960_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram961_run (by decide +kernel)

private def box27686_9_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram960_right.bind (run row27686Orientation.signs 32 0x409884a798b686a59675957487a385a380a3a073975380a2a382a372a67185715371a271876182619541534140318621762198a032a0a9402130321043a732a721a76175a2738173a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_9_gram962_run0 : Option (Grid 12) := box27686_9_gram962_run0Rows.map Grid.ofRows
private theorem box27686_9_gram962_run0_eq : (box27686_9_gram960_right.bind (run row27686Orientation.signs 32 0x409884a798b686a59675957487a385a380a3a073975380a2a382a372a67185715371a271876182619541534140318621762198a032a0a9402130321043a732a721a76175a2738173a07387a175a154a1a471a371)) = box27686_9_gram962_run0 := by decide +kernel

private def box27686_9_gram962_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram962_run0.bind (run row27686Orientation.signs 10 0x409884a798b686a59675957487a385a380a3a073))).map Grid.toRows)
private def box27686_9_gram962_run32 : Option (Grid 12) := box27686_9_gram962_run32Rows.map Grid.ofRows
private theorem box27686_9_gram962_run32_eq : (box27686_9_gram962_run0.bind (run row27686Orientation.signs 10 0x409884a798b686a59675957487a385a380a3a073)) = box27686_9_gram962_run32 := by decide +kernel

private theorem box27686_9_gram962_run : box27686_9_gram960_right.bind (run row27686Orientation.signs 42 0x409884a798b686a59675957487a385a380a3a073975380a2a382a372a67185715371a271876182619541534140318621762198a032a0a9402130321043a732a721a76175a2738173a07387a175a154a1a471a371) = box27686_9_gram962_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409884a798b686a59675957487a385a380a3a073975380a2a382a372a67185715371a271876182619541534140318621762198a032a0a9402130321043a732a721a76175a2738173a07387a175a154a1a471a371 box27686_9_gram962_run0_eq (box27686_9_gram962_run32_eq)

def box27686_9_gram962 : Tree 12 := .close 42 0x409884a798b686a59675957487a385a380a3a073975380a2a382a372a67185715371a271876182619541534140318621762198a032a0a9402130321043a732a721a76175a2738173a07387a175a154a1a471a371
private theorem box27686_9_gram962_checked : box27686_9_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram960_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram962_run (by decide +kernel)

def box27686_9_gram960 : Tree 12 := .split 41 0x762121306175762132a061a5a273a62197402130321061a5a273827381738073a65376539143a07263525371403121306320321043a787a3a27352732173a073607287a175a15471a3715371437176517031 1 10 (123738974783873) box27686_9_gram961 box27686_9_gram962
private theorem box27686_9_gram960_checked : box27686_9_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram956_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram960_run box27686_9_gram960_left_eq box27686_9_gram960_right_eq box27686_9_gram961_checked box27686_9_gram962_checked

def box27686_9_gram956 : Tree 12 := .split 7 0x213032102130321043a72173a371 1 7 (-30143445767528) box27686_9_gram957 box27686_9_gram960
private theorem box27686_9_gram956_checked : box27686_9_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram952_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram956_run box27686_9_gram956_left_eq box27686_9_gram956_right_eq box27686_9_gram957_checked box27686_9_gram960_checked

def box27686_9_gram952 : Tree 12 := .split 6 0x6320607287a175a154a1a471 3 7 (73244783899034) box27686_9_gram953 box27686_9_gram956
theorem box27686_9_gram952_checked : box27686_9_gram952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram951_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram952_run box27686_9_gram952_left_eq box27686_9_gram952_right_eq box27686_9_gram953_checked box27686_9_gram956_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
