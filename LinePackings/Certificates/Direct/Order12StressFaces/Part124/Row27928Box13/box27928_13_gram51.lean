module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box13.Bounds

/-! # Gram checks for row 27928 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_13_gram51_run : box27928_13_gram1_right.bind (run row27928Orientation.signs 0 0x0) = box27928_13_gram1_right :=
  run_from_zero row27928Orientation.signs 0 box27928_13_gram1_right

private def box27928_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram1_right 0 0 1 9 (66246808343173) false).map Grid.toRows)
private def box27928_13_gram51_left : Option (Grid 12) := box27928_13_gram51_leftRows.map Grid.ofRows
private theorem box27928_13_gram51_left_eq : splitChild? row27928Orientation.signs box27928_13_gram1_right 0 0 1 9 (66246808343173) false = box27928_13_gram51_left := by decide +kernel

private def box27928_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram1_right 0 0 1 9 (66246808343173) true).map Grid.toRows)
private def box27928_13_gram51_right : Option (Grid 12) := box27928_13_gram51_rightRows.map Grid.ofRows
private theorem box27928_13_gram51_right_eq : splitChild? row27928Orientation.signs box27928_13_gram1_right 0 0 1 9 (66246808343173) true = box27928_13_gram51_right := by decide +kernel

private def box27928_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram51_left.bind (run row27928Orientation.signs 2 0x82912190))).map Grid.toRows)
private def box27928_13_gram52_run0 : Option (Grid 12) := box27928_13_gram52_run0Rows.map Grid.ofRows
private theorem box27928_13_gram52_run0_eq : (box27928_13_gram51_left.bind (run row27928Orientation.signs 2 0x82912190)) = box27928_13_gram52_run0 := by decide +kernel

private theorem box27928_13_gram52_run : box27928_13_gram51_left.bind (run row27928Orientation.signs 2 0x82912190) = box27928_13_gram52_run0 :=
  box27928_13_gram52_run0_eq

private def box27928_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram52_run0 0 0 1 6 (126885667069854) false).map Grid.toRows)
private def box27928_13_gram52_left : Option (Grid 12) := box27928_13_gram52_leftRows.map Grid.ofRows
private theorem box27928_13_gram52_left_eq : splitChild? row27928Orientation.signs box27928_13_gram52_run0 0 0 1 6 (126885667069854) false = box27928_13_gram52_left := by decide +kernel

private def box27928_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram52_run0 0 0 1 6 (126885667069854) true).map Grid.toRows)
private def box27928_13_gram52_right : Option (Grid 12) := box27928_13_gram52_rightRows.map Grid.ofRows
private theorem box27928_13_gram52_right_eq : splitChild? row27928Orientation.signs box27928_13_gram52_run0 0 0 1 6 (126885667069854) true = box27928_13_gram52_right := by decide +kernel

private def box27928_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram52_left.bind (run row27928Orientation.signs 2 0x43615261))).map Grid.toRows)
private def box27928_13_gram53_run0 : Option (Grid 12) := box27928_13_gram53_run0Rows.map Grid.ofRows
private theorem box27928_13_gram53_run0_eq : (box27928_13_gram52_left.bind (run row27928Orientation.signs 2 0x43615261)) = box27928_13_gram53_run0 := by decide +kernel

private theorem box27928_13_gram53_run : box27928_13_gram52_left.bind (run row27928Orientation.signs 2 0x43615261) = box27928_13_gram53_run0 :=
  box27928_13_gram53_run0_eq

private def box27928_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram53_run0 0 0 1 9 (48965285242620) false).map Grid.toRows)
private def box27928_13_gram53_left : Option (Grid 12) := box27928_13_gram53_leftRows.map Grid.ofRows
private theorem box27928_13_gram53_left_eq : splitChild? row27928Orientation.signs box27928_13_gram53_run0 0 0 1 9 (48965285242620) false = box27928_13_gram53_left := by decide +kernel

private def box27928_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram53_run0 0 0 1 9 (48965285242620) true).map Grid.toRows)
private def box27928_13_gram53_right : Option (Grid 12) := box27928_13_gram53_rightRows.map Grid.ofRows
private theorem box27928_13_gram53_right_eq : splitChild? row27928Orientation.signs box27928_13_gram53_run0 0 0 1 9 (48965285242620) true = box27928_13_gram53_right := by decide +kernel

private def box27928_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram53_left.bind (run row27928Orientation.signs 8 0x21908410a19681938091903186219521))).map Grid.toRows)
private def box27928_13_gram54_run0 : Option (Grid 12) := box27928_13_gram54_run0Rows.map Grid.ofRows
private theorem box27928_13_gram54_run0_eq : (box27928_13_gram53_left.bind (run row27928Orientation.signs 8 0x21908410a19681938091903186219521)) = box27928_13_gram54_run0 := by decide +kernel

private theorem box27928_13_gram54_run : box27928_13_gram53_left.bind (run row27928Orientation.signs 8 0x21908410a19681938091903186219521) = box27928_13_gram54_run0 :=
  box27928_13_gram54_run0_eq

private def box27928_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram54_run0 0 0 1 6 (111917442373663) false).map Grid.toRows)
private def box27928_13_gram54_left : Option (Grid 12) := box27928_13_gram54_leftRows.map Grid.ofRows
private theorem box27928_13_gram54_left_eq : splitChild? row27928Orientation.signs box27928_13_gram54_run0 0 0 1 6 (111917442373663) false = box27928_13_gram54_left := by decide +kernel

private def box27928_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram54_run0 0 0 1 6 (111917442373663) true).map Grid.toRows)
private def box27928_13_gram54_right : Option (Grid 12) := box27928_13_gram54_rightRows.map Grid.ofRows
private theorem box27928_13_gram54_right_eq : splitChild? row27928Orientation.signs box27928_13_gram54_run0 0 0 1 6 (111917442373663) true = box27928_13_gram54_right := by decide +kernel

private def box27928_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram54_left.bind (run row27928Orientation.signs 13 0xb398b983b398b165b983b398b98394a1b398a196b95395616031))).map Grid.toRows)
private def box27928_13_gram55_run0 : Option (Grid 12) := box27928_13_gram55_run0Rows.map Grid.ofRows
private theorem box27928_13_gram55_run0_eq : (box27928_13_gram54_left.bind (run row27928Orientation.signs 13 0xb398b983b398b165b983b398b98394a1b398a196b95395616031)) = box27928_13_gram55_run0 := by decide +kernel

private theorem box27928_13_gram55_run : box27928_13_gram54_left.bind (run row27928Orientation.signs 13 0xb398b983b398b165b983b398b98394a1b398a196b95395616031) = box27928_13_gram55_run0 :=
  box27928_13_gram55_run0_eq

private def box27928_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram55_run0 0 0 1 9 (40324523692344) false).map Grid.toRows)
private def box27928_13_gram55_left : Option (Grid 12) := box27928_13_gram55_leftRows.map Grid.ofRows
private theorem box27928_13_gram55_left_eq : splitChild? row27928Orientation.signs box27928_13_gram55_run0 0 0 1 9 (40324523692344) false = box27928_13_gram55_left := by decide +kernel

private def box27928_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram55_run0 0 0 1 9 (40324523692344) true).map Grid.toRows)
private def box27928_13_gram55_right : Option (Grid 12) := box27928_13_gram55_rightRows.map Grid.ofRows
private theorem box27928_13_gram55_right_eq : splitChild? row27928Orientation.signs box27928_13_gram55_run0 0 0 1 9 (40324523692344) true = box27928_13_gram55_right := by decide +kernel

private def box27928_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram55_left.bind (run row27928Orientation.signs 20 0x9421942042b7b491b29142914091b198b186b695b98394a186912190b398a1968193b95395619031))).map Grid.toRows)
private def box27928_13_gram56_run0 : Option (Grid 12) := box27928_13_gram56_run0Rows.map Grid.ofRows
private theorem box27928_13_gram56_run0_eq : (box27928_13_gram55_left.bind (run row27928Orientation.signs 20 0x9421942042b7b491b29142914091b198b186b695b98394a186912190b398a1968193b95395619031)) = box27928_13_gram56_run0 := by decide +kernel

private theorem box27928_13_gram56_run : box27928_13_gram55_left.bind (run row27928Orientation.signs 20 0x9421942042b7b491b29142914091b198b186b695b98394a186912190b398a1968193b95395619031) = box27928_13_gram56_run0 :=
  box27928_13_gram56_run0_eq

def box27928_13_gram56 : Tree 12 := .close 20 0x9421942042b7b491b29142914091b198b186b695b98394a186912190b398a1968193b95395619031
private theorem box27928_13_gram56_checked : box27928_13_gram56.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram56_run (by decide +kernel)

private def box27928_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram55_right.bind (run row27928Orientation.signs 32 0x1062614260426491429140919421942042b7b283b4914291409194a0b386b186b983b653a0624091532194a03210a296b386b695b9836083a06286918291a091809140919261526194a02190b398a296a19621968193b9836083b953a06286916391a2918091609140919561926190312190))).map Grid.toRows)
private def box27928_13_gram57_run0 : Option (Grid 12) := box27928_13_gram57_run0Rows.map Grid.ofRows
private theorem box27928_13_gram57_run0_eq : (box27928_13_gram55_right.bind (run row27928Orientation.signs 32 0x1062614260426491429140919421942042b7b283b4914291409194a0b386b186b983b653a0624091532194a03210a296b386b695b9836083a06286918291a091809140919261526194a02190b398a296a19621968193b9836083b953a06286916391a2918091609140919561926190312190)) = box27928_13_gram57_run0 := by decide +kernel

private def box27928_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram57_run0.bind (run row27928Orientation.signs 25 0x1062614260426491429140919421942042b7b283b4914291409194a0b386b186b983b653a0624091532194a03210a296b386))).map Grid.toRows)
private def box27928_13_gram57_run32 : Option (Grid 12) := box27928_13_gram57_run32Rows.map Grid.ofRows
private theorem box27928_13_gram57_run32_eq : (box27928_13_gram57_run0.bind (run row27928Orientation.signs 25 0x1062614260426491429140919421942042b7b283b4914291409194a0b386b186b983b653a0624091532194a03210a296b386)) = box27928_13_gram57_run32 := by decide +kernel

private theorem box27928_13_gram57_run : box27928_13_gram55_right.bind (run row27928Orientation.signs 57 0x1062614260426491429140919421942042b7b283b4914291409194a0b386b186b983b653a0624091532194a03210a296b386b695b9836083a06286918291a091809140919261526194a02190b398a296a19621968193b9836083b953a06286916391a2918091609140919561926190312190) = box27928_13_gram57_run32 :=
  run_from_eq row27928Orientation.signs 32 25 0x1062614260426491429140919421942042b7b283b4914291409194a0b386b186b983b653a0624091532194a03210a296b386b695b9836083a06286918291a091809140919261526194a02190b398a296a19621968193b9836083b953a06286916391a2918091609140919561926190312190 box27928_13_gram57_run0_eq (box27928_13_gram57_run32_eq)

def box27928_13_gram57 : Tree 12 := .close 57 0x1062614260426491429140919421942042b7b283b4914291409194a0b386b186b983b653a0624091532194a03210a296b386b695b9836083a06286918291a091809140919261526194a02190b398a296a19621968193b9836083b953a06286916391a2918091609140919561926190312190
private theorem box27928_13_gram57_checked : box27928_13_gram57.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram55_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram57_run (by decide +kernel)

def box27928_13_gram55 : Tree 12 := .split 13 0xb398b983b398b165b983b398b98394a1b398a196b95395616031 1 9 (40324523692344) box27928_13_gram56 box27928_13_gram57
private theorem box27928_13_gram55_checked : box27928_13_gram55.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram55_run box27928_13_gram55_left_eq box27928_13_gram55_right_eq box27928_13_gram56_checked box27928_13_gram57_checked

private def box27928_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram54_right.bind (run row27928Orientation.signs 32 0xb398b983b932b398b983b283b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b932b398b983b253b398b983b283b398b983b398b983b95395215321b398b983b9538291526195213210b398a296a19621968463b9538691a291956194614361926152616431))).map Grid.toRows)
private def box27928_13_gram58_run0 : Option (Grid 12) := box27928_13_gram58_run0Rows.map Grid.ofRows
private theorem box27928_13_gram58_run0_eq : (box27928_13_gram54_right.bind (run row27928Orientation.signs 32 0xb398b983b932b398b983b283b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b932b398b983b253b398b983b283b398b983b398b983b95395215321b398b983b9538291526195213210b398a296a19621968463b9538691a291956194614361926152616431)) = box27928_13_gram58_run0 := by decide +kernel

private def box27928_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram58_run0.bind (run row27928Orientation.signs 27 0xb398b983b932b398b983b283b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b932b398b983))).map Grid.toRows)
private def box27928_13_gram58_run32 : Option (Grid 12) := box27928_13_gram58_run32Rows.map Grid.ofRows
private theorem box27928_13_gram58_run32_eq : (box27928_13_gram58_run0.bind (run row27928Orientation.signs 27 0xb398b983b932b398b983b283b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b932b398b983)) = box27928_13_gram58_run32 := by decide +kernel

private theorem box27928_13_gram58_run : box27928_13_gram54_right.bind (run row27928Orientation.signs 59 0xb398b983b932b398b983b283b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b932b398b983b253b398b983b283b398b983b398b983b95395215321b398b983b9538291526195213210b398a296a19621968463b9538691a291956194614361926152616431) = box27928_13_gram58_run32 :=
  run_from_eq row27928Orientation.signs 32 27 0xb398b983b932b398b983b283b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b932b398b983b253b398b983b283b398b983b398b983b95395215321b398b983b9538291526195213210b398a296a19621968463b9538691a291956194614361926152616431 box27928_13_gram58_run0_eq (box27928_13_gram58_run32_eq)

private def box27928_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram58_run32 0 0 1 9 (40324523692344) false).map Grid.toRows)
private def box27928_13_gram58_left : Option (Grid 12) := box27928_13_gram58_leftRows.map Grid.ofRows
private theorem box27928_13_gram58_left_eq : splitChild? row27928Orientation.signs box27928_13_gram58_run32 0 0 1 9 (40324523692344) false = box27928_13_gram58_left := by decide +kernel

private def box27928_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram58_run32 0 0 1 9 (40324523692344) true).map Grid.toRows)
private def box27928_13_gram58_right : Option (Grid 12) := box27928_13_gram58_rightRows.map Grid.ofRows
private theorem box27928_13_gram58_right_eq : splitChild? row27928Orientation.signs box27928_13_gram58_run32 0 0 1 9 (40324523692344) true = box27928_13_gram58_right := by decide +kernel

private def box27928_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram58_left.bind (run row27928Orientation.signs 32 0x86b4b694b983b653b472b932b491849142919421942064a8b1a842b784b6ba96b386ba74b274b983b283b653b472a742b491849194a042b7b486b386b186b274b983b283b653b472a062b49184914231532194a0321063a964a8b39842b7a296b486b186b165b983b283b953b653b253a062a891869184916491a3918291926152619521532194a02190321063a9b398a296a1968193b983b953a062a352a391609192615261903195212190))).map Grid.toRows)
private def box27928_13_gram59_run0 : Option (Grid 12) := box27928_13_gram59_run0Rows.map Grid.ofRows
private theorem box27928_13_gram59_run0_eq : (box27928_13_gram58_left.bind (run row27928Orientation.signs 32 0x86b4b694b983b653b472b932b491849142919421942064a8b1a842b784b6ba96b386ba74b274b983b283b653b472a742b491849194a042b7b486b386b186b274b983b283b653b472a062b49184914231532194a0321063a964a8b39842b7a296b486b186b165b983b283b953b653b253a062a891869184916491a3918291926152619521532194a02190321063a9b398a296a1968193b983b953a062a352a391609192615261903195212190)) = box27928_13_gram59_run0 := by decide +kernel

private def box27928_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram59_run0.bind (run row27928Orientation.signs 32 0x86b4b694b983b653b472b932b491849142919421942064a8b1a842b784b6ba96b386ba74b274b983b283b653b472a742b491849194a042b7b486b386b186b274b983b283b653b472a062b49184914231532194a0321063a964a8b39842b7a296b486b186b165b983b283b953))).map Grid.toRows)
private def box27928_13_gram59_run32 : Option (Grid 12) := box27928_13_gram59_run32Rows.map Grid.ofRows
private theorem box27928_13_gram59_run32_eq : (box27928_13_gram59_run0.bind (run row27928Orientation.signs 32 0x86b4b694b983b653b472b932b491849142919421942064a8b1a842b784b6ba96b386ba74b274b983b283b653b472a742b491849194a042b7b486b386b186b274b983b283b653b472a062b49184914231532194a0321063a964a8b39842b7a296b486b186b165b983b283b953)) = box27928_13_gram59_run32 := by decide +kernel

private def box27928_13_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram59_run32.bind (run row27928Orientation.signs 22 0x86b4b694b983b653b472b932b491849142919421942064a8b1a842b784b6ba96b386ba74b274b983b283b653))).map Grid.toRows)
private def box27928_13_gram59_run64 : Option (Grid 12) := box27928_13_gram59_run64Rows.map Grid.ofRows
private theorem box27928_13_gram59_run64_eq : (box27928_13_gram59_run32.bind (run row27928Orientation.signs 22 0x86b4b694b983b653b472b932b491849142919421942064a8b1a842b784b6ba96b386ba74b274b983b283b653)) = box27928_13_gram59_run64 := by decide +kernel

private theorem box27928_13_gram59_run : box27928_13_gram58_left.bind (run row27928Orientation.signs 86 0x86b4b694b983b653b472b932b491849142919421942064a8b1a842b784b6ba96b386ba74b274b983b283b653b472a742b491849194a042b7b486b386b186b274b983b283b653b472a062b49184914231532194a0321063a964a8b39842b7a296b486b186b165b983b283b953b653b253a062a891869184916491a3918291926152619521532194a02190321063a9b398a296a1968193b983b953a062a352a391609192615261903195212190) = box27928_13_gram59_run64 :=
  run_from_eq row27928Orientation.signs 32 54 0x86b4b694b983b653b472b932b491849142919421942064a8b1a842b784b6ba96b386ba74b274b983b283b653b472a742b491849194a042b7b486b386b186b274b983b283b653b472a062b49184914231532194a0321063a964a8b39842b7a296b486b186b165b983b283b953b653b253a062a891869184916491a3918291926152619521532194a02190321063a9b398a296a1968193b983b953a062a352a391609192615261903195212190 box27928_13_gram59_run0_eq (run_from_eq row27928Orientation.signs 32 22 0x86b4b694b983b653b472b932b491849142919421942064a8b1a842b784b6ba96b386ba74b274b983b283b653b472a742b491849194a042b7b486b386b186b274b983b283b653b472a062b49184914231532194a0321063a964a8b39842b7a296b486b186b165b983b283b953 box27928_13_gram59_run32_eq (box27928_13_gram59_run64_eq))

def box27928_13_gram59 : Tree 12 := .close 86 0x86b4b694b983b653b472b932b491849142919421942064a8b1a842b784b6ba96b386ba74b274b983b283b653b472a742b491849194a042b7b486b386b186b274b983b283b653b472a062b49184914231532194a0321063a964a8b39842b7a296b486b186b165b983b283b953b653b253a062a891869184916491a3918291926152619521532194a02190321063a9b398a296a1968193b983b953a062a352a391609192615261903195212190
private theorem box27928_13_gram59_checked : box27928_13_gram59.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram59_run (by decide +kernel)

private def box27928_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram58_right.bind (run row27928Orientation.signs 6 0x903190212190912021969031))).map Grid.toRows)
private def box27928_13_gram60_run0 : Option (Grid 12) := box27928_13_gram60_run0Rows.map Grid.ofRows
private theorem box27928_13_gram60_run0_eq : (box27928_13_gram58_right.bind (run row27928Orientation.signs 6 0x903190212190912021969031)) = box27928_13_gram60_run0 := by decide +kernel

private theorem box27928_13_gram60_run : box27928_13_gram58_right.bind (run row27928Orientation.signs 6 0x903190212190912021969031) = box27928_13_gram60_run0 :=
  box27928_13_gram60_run0_eq

def box27928_13_gram60 : Tree 12 := .close 6 0x903190212190912021969031
private theorem box27928_13_gram60_checked : box27928_13_gram60.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram60_run (by decide +kernel)

def box27928_13_gram58 : Tree 12 := .split 59 0xb398b983b932b398b983b283b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b932b398b983b253b398b983b283b398b983b398b983b95395215321b398b983b9538291526195213210b398a296a19621968463b9538691a291956194614361926152616431 1 9 (40324523692344) box27928_13_gram59 box27928_13_gram60
private theorem box27928_13_gram58_checked : box27928_13_gram58.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram58_run box27928_13_gram58_left_eq box27928_13_gram58_right_eq box27928_13_gram59_checked box27928_13_gram60_checked

def box27928_13_gram54 : Tree 12 := .split 8 0x21908410a19681938091903186219521 1 6 (111917442373663) box27928_13_gram55 box27928_13_gram58
private theorem box27928_13_gram54_checked : box27928_13_gram54.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram54_run box27928_13_gram54_left_eq box27928_13_gram54_right_eq box27928_13_gram55_checked box27928_13_gram58_checked

private def box27928_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram53_right.bind (run row27928Orientation.signs 32 0xb283b2737382b37282913291926121903210b38673648193b283b65373827632913264914391829132919261903194a02190321063a9b3867364b653a362a0627632913286915321902160212190321063a9a296b386b68573648193a39261926092b3827382736276428532913286916491a39143918291329140918561436192615261b2514231862194a02190321063a9a1965263a392a1926192a362a0628691a391a29182913291926190216021219092103210a1962196819390312190))).map Grid.toRows)
private def box27928_13_gram61_run0 : Option (Grid 12) := box27928_13_gram61_run0Rows.map Grid.ofRows
private theorem box27928_13_gram61_run0_eq : (box27928_13_gram53_right.bind (run row27928Orientation.signs 32 0xb283b2737382b37282913291926121903210b38673648193b283b65373827632913264914391829132919261903194a02190321063a9b3867364b653a362a0627632913286915321902160212190321063a9a296b386b68573648193a39261926092b3827382736276428532913286916491a39143918291329140918561436192615261b2514231862194a02190321063a9a1965263a392a1926192a362a0628691a391a29182913291926190216021219092103210a1962196819390312190)) = box27928_13_gram61_run0 := by decide +kernel

private def box27928_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram61_run0.bind (run row27928Orientation.signs 32 0xb283b2737382b37282913291926121903210b38673648193b283b65373827632913264914391829132919261903194a02190321063a9b3867364b653a362a0627632913286915321902160212190321063a9a296b386b68573648193a39261926092b3827382736276428532913286916491a391439182913291409185614361))).map Grid.toRows)
private def box27928_13_gram61_run32 : Option (Grid 12) := box27928_13_gram61_run32Rows.map Grid.ofRows
private theorem box27928_13_gram61_run32_eq : (box27928_13_gram61_run0.bind (run row27928Orientation.signs 32 0xb283b2737382b37282913291926121903210b38673648193b283b65373827632913264914391829132919261903194a02190321063a9b3867364b653a362a0627632913286915321902160212190321063a9a296b386b68573648193a39261926092b3827382736276428532913286916491a391439182913291409185614361)) = box27928_13_gram61_run32 := by decide +kernel

private def box27928_13_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram61_run32.bind (run row27928Orientation.signs 32 0xb283b2737382b37282913291926121903210b38673648193b283b65373827632913264914391829132919261903194a02190321063a9b3867364b653a362a062))).map Grid.toRows)
private def box27928_13_gram61_run64 : Option (Grid 12) := box27928_13_gram61_run64Rows.map Grid.ofRows
private theorem box27928_13_gram61_run64_eq : (box27928_13_gram61_run32.bind (run row27928Orientation.signs 32 0xb283b2737382b37282913291926121903210b38673648193b283b65373827632913264914391829132919261903194a02190321063a9b3867364b653a362a062)) = box27928_13_gram61_run64 := by decide +kernel

private theorem box27928_13_gram61_run : box27928_13_gram53_right.bind (run row27928Orientation.signs 96 0xb283b2737382b37282913291926121903210b38673648193b283b65373827632913264914391829132919261903194a02190321063a9b3867364b653a362a0627632913286915321902160212190321063a9a296b386b68573648193a39261926092b3827382736276428532913286916491a39143918291329140918561436192615261b2514231862194a02190321063a9a1965263a392a1926192a362a0628691a391a29182913291926190216021219092103210a1962196819390312190) = box27928_13_gram61_run64 :=
  run_from_eq row27928Orientation.signs 32 64 0xb283b2737382b37282913291926121903210b38673648193b283b65373827632913264914391829132919261903194a02190321063a9b3867364b653a362a0627632913286915321902160212190321063a9a296b386b68573648193a39261926092b3827382736276428532913286916491a39143918291329140918561436192615261b2514231862194a02190321063a9a1965263a392a1926192a362a0628691a391a29182913291926190216021219092103210a1962196819390312190 box27928_13_gram61_run0_eq (run_from_eq row27928Orientation.signs 32 32 0xb283b2737382b37282913291926121903210b38673648193b283b65373827632913264914391829132919261903194a02190321063a9b3867364b653a362a0627632913286915321902160212190321063a9a296b386b68573648193a39261926092b3827382736276428532913286916491a391439182913291409185614361 box27928_13_gram61_run32_eq (box27928_13_gram61_run64_eq))

def box27928_13_gram61 : Tree 12 := .close 96 0xb283b2737382b37282913291926121903210b38673648193b283b65373827632913264914391829132919261903194a02190321063a9b3867364b653a362a0627632913286915321902160212190321063a9a296b386b68573648193a39261926092b3827382736276428532913286916491a39143918291329140918561436192615261b2514231862194a02190321063a9a1965263a392a1926192a362a0628691a391a29182913291926190216021219092103210a1962196819390312190
private theorem box27928_13_gram61_checked : box27928_13_gram61.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram61_run (by decide +kernel)

def box27928_13_gram53 : Tree 12 := .split 2 0x43615261 1 9 (48965285242620) box27928_13_gram54 box27928_13_gram61
private theorem box27928_13_gram53_checked : box27928_13_gram53.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram53_run box27928_13_gram53_left_eq box27928_13_gram53_right_eq box27928_13_gram54_checked box27928_13_gram61_checked

private def box27928_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram52_right.bind (run row27928Orientation.signs 2 0x92102196))).map Grid.toRows)
private def box27928_13_gram62_run0 : Option (Grid 12) := box27928_13_gram62_run0Rows.map Grid.ofRows
private theorem box27928_13_gram62_run0_eq : (box27928_13_gram52_right.bind (run row27928Orientation.signs 2 0x92102196)) = box27928_13_gram62_run0 := by decide +kernel

private theorem box27928_13_gram62_run : box27928_13_gram52_right.bind (run row27928Orientation.signs 2 0x92102196) = box27928_13_gram62_run0 :=
  box27928_13_gram62_run0_eq

def box27928_13_gram62 : Tree 12 := .close 2 0x92102196
private theorem box27928_13_gram62_checked : box27928_13_gram62.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram62_run (by decide +kernel)

def box27928_13_gram52 : Tree 12 := .split 2 0x82912190 1 6 (126885667069854) box27928_13_gram53 box27928_13_gram62
private theorem box27928_13_gram52_checked : box27928_13_gram52.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram52_run box27928_13_gram52_left_eq box27928_13_gram52_right_eq box27928_13_gram53_checked box27928_13_gram62_checked

private def box27928_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram51_right.bind (run row27928Orientation.signs 4 0x9210219691622190))).map Grid.toRows)
private def box27928_13_gram63_run0 : Option (Grid 12) := box27928_13_gram63_run0Rows.map Grid.ofRows
private theorem box27928_13_gram63_run0_eq : (box27928_13_gram51_right.bind (run row27928Orientation.signs 4 0x9210219691622190)) = box27928_13_gram63_run0 := by decide +kernel

private theorem box27928_13_gram63_run : box27928_13_gram51_right.bind (run row27928Orientation.signs 4 0x9210219691622190) = box27928_13_gram63_run0 :=
  box27928_13_gram63_run0_eq

def box27928_13_gram63 : Tree 12 := .close 4 0x9210219691622190
private theorem box27928_13_gram63_checked : box27928_13_gram63.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram63_run (by decide +kernel)

def box27928_13_gram51 : Tree 12 := .split 0 0x0 1 9 (66246808343173) box27928_13_gram52 box27928_13_gram63
theorem box27928_13_gram51_checked : box27928_13_gram51.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram51_run box27928_13_gram51_left_eq box27928_13_gram51_right_eq box27928_13_gram52_checked box27928_13_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
