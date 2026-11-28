module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.Bounds

/-! # Gram checks for row 30129 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_11_gram19_run : box30129_11_gram18_left.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram18_left :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram18_left

private def box30129_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram18_left 0 0 5 8 (-111845513304618) false).map Grid.toRows)
private def box30129_11_gram19_left : Option (Grid 12) := box30129_11_gram19_leftRows.map Grid.ofRows
private theorem box30129_11_gram19_left_eq : splitChild? row30129Orientation.signs box30129_11_gram18_left 0 0 5 8 (-111845513304618) false = box30129_11_gram19_left := by decide +kernel

private def box30129_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram18_left 0 0 5 8 (-111845513304618) true).map Grid.toRows)
private def box30129_11_gram19_right : Option (Grid 12) := box30129_11_gram19_rightRows.map Grid.ofRows
private theorem box30129_11_gram19_right_eq : splitChild? row30129Orientation.signs box30129_11_gram18_left 0 0 5 8 (-111845513304618) true = box30129_11_gram19_right := by decide +kernel

private def box30129_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram19_left.bind (run row30129Orientation.signs 32 0x86b1612060a1a0816152a05280526052502161baa6b8a6b586b5a1b581b521b5ba85b2656582865285ba21bab2a886b5a1b5ba85a285b26585ba61b5ba85b1946582865285bab5a8ba85b485b185))).map Grid.toRows)
private def box30129_11_gram20_run0 : Option (Grid 12) := box30129_11_gram20_run0Rows.map Grid.ofRows
private theorem box30129_11_gram20_run0_eq : (box30129_11_gram19_left.bind (run row30129Orientation.signs 32 0x86b1612060a1a0816152a05280526052502161baa6b8a6b586b5a1b581b521b5ba85b2656582865285ba21bab2a886b5a1b5ba85a285b26585ba61b5ba85b1946582865285bab5a8ba85b485b185)) = box30129_11_gram20_run0 := by decide +kernel

private def box30129_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram20_run0.bind (run row30129Orientation.signs 7 0x86b1612060a1a0816152a0528052))).map Grid.toRows)
private def box30129_11_gram20_run32 : Option (Grid 12) := box30129_11_gram20_run32Rows.map Grid.ofRows
private theorem box30129_11_gram20_run32_eq : (box30129_11_gram20_run0.bind (run row30129Orientation.signs 7 0x86b1612060a1a0816152a0528052)) = box30129_11_gram20_run32 := by decide +kernel

private theorem box30129_11_gram20_run : box30129_11_gram19_left.bind (run row30129Orientation.signs 39 0x86b1612060a1a0816152a05280526052502161baa6b8a6b586b5a1b581b521b5ba85b2656582865285ba21bab2a886b5a1b5ba85a285b26585ba61b5ba85b1946582865285bab5a8ba85b485b185) = box30129_11_gram20_run32 :=
  run_from_eq row30129Orientation.signs 32 7 0x86b1612060a1a0816152a05280526052502161baa6b8a6b586b5a1b581b521b5ba85b2656582865285ba21bab2a886b5a1b5ba85a285b26585ba61b5ba85b1946582865285bab5a8ba85b485b185 box30129_11_gram20_run0_eq (box30129_11_gram20_run32_eq)

def box30129_11_gram20 : Tree 12 := .close 39 0x86b1612060a1a0816152a05280526052502161baa6b8a6b586b5a1b581b521b5ba85b2656582865285ba21bab2a886b5a1b5ba85a285b26585ba61b5ba85b1946582865285bab5a8ba85b485b185
private theorem box30129_11_gram20_checked : box30129_11_gram20.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram20_run (by decide +kernel)

private def box30129_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram19_right.bind (run row30129Orientation.signs 5 0xba85a285b18565828652))).map Grid.toRows)
private def box30129_11_gram21_run0 : Option (Grid 12) := box30129_11_gram21_run0Rows.map Grid.ofRows
private theorem box30129_11_gram21_run0_eq : (box30129_11_gram19_right.bind (run row30129Orientation.signs 5 0xba85a285b18565828652)) = box30129_11_gram21_run0 := by decide +kernel

private theorem box30129_11_gram21_run : box30129_11_gram19_right.bind (run row30129Orientation.signs 5 0xba85a285b18565828652) = box30129_11_gram21_run0 :=
  box30129_11_gram21_run0_eq

private def box30129_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram21_run0 0 0 4 5 (95243459325047) false).map Grid.toRows)
private def box30129_11_gram21_left : Option (Grid 12) := box30129_11_gram21_leftRows.map Grid.ofRows
private theorem box30129_11_gram21_left_eq : splitChild? row30129Orientation.signs box30129_11_gram21_run0 0 0 4 5 (95243459325047) false = box30129_11_gram21_left := by decide +kernel

private def box30129_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram21_run0 0 0 4 5 (95243459325047) true).map Grid.toRows)
private def box30129_11_gram21_right : Option (Grid 12) := box30129_11_gram21_rightRows.map Grid.ofRows
private theorem box30129_11_gram21_right_eq : splitChild? row30129Orientation.signs box30129_11_gram21_run0 0 0 4 5 (95243459325047) true = box30129_11_gram21_right := by decide +kernel

private theorem box30129_11_gram22_run : box30129_11_gram21_left.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram21_left :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram21_left

private def box30129_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram21_left 0 0 2 8 (-190567104879468) false).map Grid.toRows)
private def box30129_11_gram22_left : Option (Grid 12) := box30129_11_gram22_leftRows.map Grid.ofRows
private theorem box30129_11_gram22_left_eq : splitChild? row30129Orientation.signs box30129_11_gram21_left 0 0 2 8 (-190567104879468) false = box30129_11_gram22_left := by decide +kernel

private def box30129_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram21_left 0 0 2 8 (-190567104879468) true).map Grid.toRows)
private def box30129_11_gram22_right : Option (Grid 12) := box30129_11_gram22_rightRows.map Grid.ofRows
private theorem box30129_11_gram22_right_eq : splitChild? row30129Orientation.signs box30129_11_gram21_left 0 0 2 8 (-190567104879468) true = box30129_11_gram22_right := by decide +kernel

private def box30129_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram22_left.bind (run row30129Orientation.signs 32 0x64b886b5648575a46582856286528052408186b581b5a465b1946582856286b5a6856582856286528052a6b864b886b5b48565828562865286b565828562865286b56582856286b565828562865286b56582856286b565828562865286b5658286b56582865286b5a68265828652))).map Grid.toRows)
private def box30129_11_gram23_run0 : Option (Grid 12) := box30129_11_gram23_run0Rows.map Grid.ofRows
private theorem box30129_11_gram23_run0_eq : (box30129_11_gram22_left.bind (run row30129Orientation.signs 32 0x64b886b5648575a46582856286528052408186b581b5a465b1946582856286b5a6856582856286528052a6b864b886b5b48565828562865286b565828562865286b56582856286b565828562865286b56582856286b565828562865286b5658286b56582865286b5a68265828652)) = box30129_11_gram23_run0 := by decide +kernel

private def box30129_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram23_run0.bind (run row30129Orientation.signs 23 0x64b886b5648575a46582856286528052408186b581b5a465b1946582856286b5a6856582856286528052a6b864b8))).map Grid.toRows)
private def box30129_11_gram23_run32 : Option (Grid 12) := box30129_11_gram23_run32Rows.map Grid.ofRows
private theorem box30129_11_gram23_run32_eq : (box30129_11_gram23_run0.bind (run row30129Orientation.signs 23 0x64b886b5648575a46582856286528052408186b581b5a465b1946582856286b5a6856582856286528052a6b864b8)) = box30129_11_gram23_run32 := by decide +kernel

private theorem box30129_11_gram23_run : box30129_11_gram22_left.bind (run row30129Orientation.signs 55 0x64b886b5648575a46582856286528052408186b581b5a465b1946582856286b5a6856582856286528052a6b864b886b5b48565828562865286b565828562865286b56582856286b565828562865286b56582856286b565828562865286b5658286b56582865286b5a68265828652) = box30129_11_gram23_run32 :=
  run_from_eq row30129Orientation.signs 32 23 0x64b886b5648575a46582856286528052408186b581b5a465b1946582856286b5a6856582856286528052a6b864b886b5b48565828562865286b565828562865286b56582856286b565828562865286b56582856286b565828562865286b5658286b56582865286b5a68265828652 box30129_11_gram23_run0_eq (box30129_11_gram23_run32_eq)

private def box30129_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram23_run32 0 0 4 5 (84306897591333) false).map Grid.toRows)
private def box30129_11_gram23_left : Option (Grid 12) := box30129_11_gram23_leftRows.map Grid.ofRows
private theorem box30129_11_gram23_left_eq : splitChild? row30129Orientation.signs box30129_11_gram23_run32 0 0 4 5 (84306897591333) false = box30129_11_gram23_left := by decide +kernel

private def box30129_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram23_run32 0 0 4 5 (84306897591333) true).map Grid.toRows)
private def box30129_11_gram23_right : Option (Grid 12) := box30129_11_gram23_rightRows.map Grid.ofRows
private theorem box30129_11_gram23_right_eq : splitChild? row30129Orientation.signs box30129_11_gram23_run32 0 0 4 5 (84306897591333) true = box30129_11_gram23_right := by decide +kernel

private def box30129_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram23_left.bind (run row30129Orientation.signs 32 0x6054607340817085406575a48062805250b15041b1a6ba85a685b1946074706365828562b0624062615264b8b2a842a861a8b28686b5b485a2854285b1852185a46581946074986487649654765470636582856286524081a6b864b8a2b8b28686b5ba85a685648581947684b084986498549654765491546054658285628652805240815041))).map Grid.toRows)
private def box30129_11_gram24_run0 : Option (Grid 12) := box30129_11_gram24_run0Rows.map Grid.ofRows
private theorem box30129_11_gram24_run0_eq : (box30129_11_gram23_left.bind (run row30129Orientation.signs 32 0x6054607340817085406575a48062805250b15041b1a6ba85a685b1946074706365828562b0624062615264b8b2a842a861a8b28686b5b485a2854285b1852185a46581946074986487649654765470636582856286524081a6b864b8a2b8b28686b5ba85a685648581947684b084986498549654765491546054658285628652805240815041)) = box30129_11_gram24_run0 := by decide +kernel

private def box30129_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram24_run0.bind (run row30129Orientation.signs 32 0x6054607340817085406575a48062805250b15041b1a6ba85a685b1946074706365828562b0624062615264b8b2a842a861a8b28686b5b485a2854285b1852185a46581946074))).map Grid.toRows)
private def box30129_11_gram24_run32 : Option (Grid 12) := box30129_11_gram24_run32Rows.map Grid.ofRows
private theorem box30129_11_gram24_run32_eq : (box30129_11_gram24_run0.bind (run row30129Orientation.signs 32 0x6054607340817085406575a48062805250b15041b1a6ba85a685b1946074706365828562b0624062615264b8b2a842a861a8b28686b5b485a2854285b1852185a46581946074)) = box30129_11_gram24_run32 := by decide +kernel

private def box30129_11_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram24_run32.bind (run row30129Orientation.signs 3 0x605460734081))).map Grid.toRows)
private def box30129_11_gram24_run64 : Option (Grid 12) := box30129_11_gram24_run64Rows.map Grid.ofRows
private theorem box30129_11_gram24_run64_eq : (box30129_11_gram24_run32.bind (run row30129Orientation.signs 3 0x605460734081)) = box30129_11_gram24_run64 := by decide +kernel

private theorem box30129_11_gram24_run : box30129_11_gram23_left.bind (run row30129Orientation.signs 67 0x6054607340817085406575a48062805250b15041b1a6ba85a685b1946074706365828562b0624062615264b8b2a842a861a8b28686b5b485a2854285b1852185a46581946074986487649654765470636582856286524081a6b864b8a2b8b28686b5ba85a685648581947684b084986498549654765491546054658285628652805240815041) = box30129_11_gram24_run64 :=
  run_from_eq row30129Orientation.signs 32 35 0x6054607340817085406575a48062805250b15041b1a6ba85a685b1946074706365828562b0624062615264b8b2a842a861a8b28686b5b485a2854285b1852185a46581946074986487649654765470636582856286524081a6b864b8a2b8b28686b5ba85a685648581947684b084986498549654765491546054658285628652805240815041 box30129_11_gram24_run0_eq (run_from_eq row30129Orientation.signs 32 3 0x6054607340817085406575a48062805250b15041b1a6ba85a685b1946074706365828562b0624062615264b8b2a842a861a8b28686b5b485a2854285b1852185a46581946074 box30129_11_gram24_run32_eq (box30129_11_gram24_run64_eq))

def box30129_11_gram24 : Tree 12 := .close 67 0x6054607340817085406575a48062805250b15041b1a6ba85a685b1946074706365828562b0624062615264b8b2a842a861a8b28686b5b485a2854285b1852185a46581946074986487649654765470636582856286524081a6b864b8a2b8b28686b5ba85a685648581947684b084986498549654765491546054658285628652805240815041
private theorem box30129_11_gram24_checked : box30129_11_gram24.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram24_run (by decide +kernel)

private def box30129_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram23_right.bind (run row30129Orientation.signs 32 0xb651612021ba65b8a2b821b8b5a8b2a881b6b1a6b28686b5b194607476547063658285624062865260a14081ba61b451645161bab1a686b561b5b1946194a0626152a05280525041a6b896b8a2b842b8b2a861a8b286ba85a685b4856485a28521858194768498649854965476549154605465828562))).map Grid.toRows)
private def box30129_11_gram25_run0 : Option (Grid 12) := box30129_11_gram25_run0Rows.map Grid.ofRows
private theorem box30129_11_gram25_run0_eq : (box30129_11_gram23_right.bind (run row30129Orientation.signs 32 0xb651612021ba65b8a2b821b8b5a8b2a881b6b1a6b28686b5b194607476547063658285624062865260a14081ba61b451645161bab1a686b561b5b1946194a0626152a05280525041a6b896b8a2b842b8b2a861a8b286ba85a685b4856485a28521858194768498649854965476549154605465828562)) = box30129_11_gram25_run0 := by decide +kernel

private def box30129_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram25_run0.bind (run row30129Orientation.signs 27 0xb651612021ba65b8a2b821b8b5a8b2a881b6b1a6b28686b5b194607476547063658285624062865260a14081ba61b451645161bab1a6))).map Grid.toRows)
private def box30129_11_gram25_run32 : Option (Grid 12) := box30129_11_gram25_run32Rows.map Grid.ofRows
private theorem box30129_11_gram25_run32_eq : (box30129_11_gram25_run0.bind (run row30129Orientation.signs 27 0xb651612021ba65b8a2b821b8b5a8b2a881b6b1a6b28686b5b194607476547063658285624062865260a14081ba61b451645161bab1a6)) = box30129_11_gram25_run32 := by decide +kernel

private theorem box30129_11_gram25_run : box30129_11_gram23_right.bind (run row30129Orientation.signs 59 0xb651612021ba65b8a2b821b8b5a8b2a881b6b1a6b28686b5b194607476547063658285624062865260a14081ba61b451645161bab1a686b561b5b1946194a0626152a05280525041a6b896b8a2b842b8b2a861a8b286ba85a685b4856485a28521858194768498649854965476549154605465828562) = box30129_11_gram25_run32 :=
  run_from_eq row30129Orientation.signs 32 27 0xb651612021ba65b8a2b821b8b5a8b2a881b6b1a6b28686b5b194607476547063658285624062865260a14081ba61b451645161bab1a686b561b5b1946194a0626152a05280525041a6b896b8a2b842b8b2a861a8b286ba85a685b4856485a28521858194768498649854965476549154605465828562 box30129_11_gram25_run0_eq (box30129_11_gram25_run32_eq)

def box30129_11_gram25 : Tree 12 := .close 59 0xb651612021ba65b8a2b821b8b5a8b2a881b6b1a6b28686b5b194607476547063658285624062865260a14081ba61b451645161bab1a686b561b5b1946194a0626152a05280525041a6b896b8a2b842b8b2a861a8b286ba85a685b4856485a28521858194768498649854965476549154605465828562
private theorem box30129_11_gram25_checked : box30129_11_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram25_run (by decide +kernel)

def box30129_11_gram23 : Tree 12 := .split 55 0x64b886b5648575a46582856286528052408186b581b5a465b1946582856286b5a6856582856286528052a6b864b886b5b48565828562865286b565828562865286b56582856286b565828562865286b56582856286b565828562865286b5658286b56582865286b5a68265828652 4 5 (84306897591333) box30129_11_gram24 box30129_11_gram25
private theorem box30129_11_gram23_checked : box30129_11_gram23.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram23_run box30129_11_gram23_left_eq box30129_11_gram23_right_eq box30129_11_gram24_checked box30129_11_gram25_checked

private def box30129_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram22_right.bind (run row30129Orientation.signs 13 0xa6b864b886b5a6856582865286b56582865286b5a68265828652))).map Grid.toRows)
private def box30129_11_gram26_run0 : Option (Grid 12) := box30129_11_gram26_run0Rows.map Grid.ofRows
private theorem box30129_11_gram26_run0_eq : (box30129_11_gram22_right.bind (run row30129Orientation.signs 13 0xa6b864b886b5a6856582865286b56582865286b5a68265828652)) = box30129_11_gram26_run0 := by decide +kernel

private theorem box30129_11_gram26_run : box30129_11_gram22_right.bind (run row30129Orientation.signs 13 0xa6b864b886b5a6856582865286b56582865286b5a68265828652) = box30129_11_gram26_run0 :=
  box30129_11_gram26_run0_eq

private def box30129_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram26_run0 0 0 5 8 (-98620056599000) false).map Grid.toRows)
private def box30129_11_gram26_left : Option (Grid 12) := box30129_11_gram26_leftRows.map Grid.ofRows
private theorem box30129_11_gram26_left_eq : splitChild? row30129Orientation.signs box30129_11_gram26_run0 0 0 5 8 (-98620056599000) false = box30129_11_gram26_left := by decide +kernel

private def box30129_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram26_run0 0 0 5 8 (-98620056599000) true).map Grid.toRows)
private def box30129_11_gram26_right : Option (Grid 12) := box30129_11_gram26_rightRows.map Grid.ofRows
private theorem box30129_11_gram26_right_eq : splitChild? row30129Orientation.signs box30129_11_gram26_run0 0 0 5 8 (-98620056599000) true = box30129_11_gram26_right := by decide +kernel

private def box30129_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram26_left.bind (run row30129Orientation.signs 32 0x6073764270a160a1a061645161baa6b864b872a57195ba85a685a16575a471a4b194a07360736582a062865261527642a361b45164513120321061baa6b864b8a2b842b8b1a6b586b28686b521b572a5a685b465a465b165a1657564726421546073a6826582865261527642645161ba21baa6b864b8a2b842b861a8b28686b581b572a5ba8575a4b194658286526152b5a8b2a886b5b485a285a46565828652))).map Grid.toRows)
private def box30129_11_gram27_run0 : Option (Grid 12) := box30129_11_gram27_run0Rows.map Grid.ofRows
private theorem box30129_11_gram27_run0_eq : (box30129_11_gram26_left.bind (run row30129Orientation.signs 32 0x6073764270a160a1a061645161baa6b864b872a57195ba85a685a16575a471a4b194a07360736582a062865261527642a361b45164513120321061baa6b864b8a2b842b8b1a6b586b28686b521b572a5a685b465a465b165a1657564726421546073a6826582865261527642645161ba21baa6b864b8a2b842b861a8b28686b581b572a5ba8575a4b194658286526152b5a8b2a886b5b485a285a46565828652)) = box30129_11_gram27_run0 := by decide +kernel

private def box30129_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram27_run0.bind (run row30129Orientation.signs 32 0x6073764270a160a1a061645161baa6b864b872a57195ba85a685a16575a471a4b194a07360736582a062865261527642a361b45164513120321061baa6b864b8a2b842b8b1a6b586b28686b521b572a5a685b465a465b165a165756472642154))).map Grid.toRows)
private def box30129_11_gram27_run32 : Option (Grid 12) := box30129_11_gram27_run32Rows.map Grid.ofRows
private theorem box30129_11_gram27_run32_eq : (box30129_11_gram27_run0.bind (run row30129Orientation.signs 32 0x6073764270a160a1a061645161baa6b864b872a57195ba85a685a16575a471a4b194a07360736582a062865261527642a361b45164513120321061baa6b864b8a2b842b8b1a6b586b28686b521b572a5a685b465a465b165a165756472642154)) = box30129_11_gram27_run32 := by decide +kernel

private def box30129_11_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram27_run32.bind (run row30129Orientation.signs 16 0x6073764270a160a1a061645161baa6b864b872a57195ba85a685a16575a471a4))).map Grid.toRows)
private def box30129_11_gram27_run64 : Option (Grid 12) := box30129_11_gram27_run64Rows.map Grid.ofRows
private theorem box30129_11_gram27_run64_eq : (box30129_11_gram27_run32.bind (run row30129Orientation.signs 16 0x6073764270a160a1a061645161baa6b864b872a57195ba85a685a16575a471a4)) = box30129_11_gram27_run64 := by decide +kernel

private theorem box30129_11_gram27_run : box30129_11_gram26_left.bind (run row30129Orientation.signs 80 0x6073764270a160a1a061645161baa6b864b872a57195ba85a685a16575a471a4b194a07360736582a062865261527642a361b45164513120321061baa6b864b8a2b842b8b1a6b586b28686b521b572a5a685b465a465b165a1657564726421546073a6826582865261527642645161ba21baa6b864b8a2b842b861a8b28686b581b572a5ba8575a4b194658286526152b5a8b2a886b5b485a285a46565828652) = box30129_11_gram27_run64 :=
  run_from_eq row30129Orientation.signs 32 48 0x6073764270a160a1a061645161baa6b864b872a57195ba85a685a16575a471a4b194a07360736582a062865261527642a361b45164513120321061baa6b864b8a2b842b8b1a6b586b28686b521b572a5a685b465a465b165a1657564726421546073a6826582865261527642645161ba21baa6b864b8a2b842b861a8b28686b581b572a5ba8575a4b194658286526152b5a8b2a886b5b485a285a46565828652 box30129_11_gram27_run0_eq (run_from_eq row30129Orientation.signs 32 16 0x6073764270a160a1a061645161baa6b864b872a57195ba85a685a16575a471a4b194a07360736582a062865261527642a361b45164513120321061baa6b864b8a2b842b8b1a6b586b28686b521b572a5a685b465a465b165a165756472642154 box30129_11_gram27_run32_eq (box30129_11_gram27_run64_eq))

def box30129_11_gram27 : Tree 12 := .close 80 0x6073764270a160a1a061645161baa6b864b872a57195ba85a685a16575a471a4b194a07360736582a062865261527642a361b45164513120321061baa6b864b8a2b842b8b1a6b586b28686b521b572a5a685b465a465b165a1657564726421546073a6826582865261527642645161ba21baa6b864b8a2b842b861a8b28686b581b572a5ba8575a4b194658286526152b5a8b2a886b5b485a285a46565828652
private theorem box30129_11_gram27_checked : box30129_11_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram27_run (by decide +kernel)

private def box30129_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram26_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_11_gram28_run0 : Option (Grid 12) := box30129_11_gram28_run0Rows.map Grid.ofRows
private theorem box30129_11_gram28_run0_eq : (box30129_11_gram26_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_11_gram28_run0 := by decide +kernel

private theorem box30129_11_gram28_run : box30129_11_gram26_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_11_gram28_run0 :=
  box30129_11_gram28_run0_eq

def box30129_11_gram28 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_11_gram28_checked : box30129_11_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram28_run (by decide +kernel)

def box30129_11_gram26 : Tree 12 := .split 13 0xa6b864b886b5a6856582865286b56582865286b5a68265828652 5 8 (-98620056599000) box30129_11_gram27 box30129_11_gram28
private theorem box30129_11_gram26_checked : box30129_11_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram26_run box30129_11_gram26_left_eq box30129_11_gram26_right_eq box30129_11_gram27_checked box30129_11_gram28_checked

def box30129_11_gram22 : Tree 12 := .split 0 0x0 2 8 (-190567104879468) box30129_11_gram23 box30129_11_gram26
private theorem box30129_11_gram22_checked : box30129_11_gram22.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram22_run box30129_11_gram22_left_eq box30129_11_gram22_right_eq box30129_11_gram23_checked box30129_11_gram26_checked

private def box30129_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram21_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_11_gram29_run0 : Option (Grid 12) := box30129_11_gram29_run0Rows.map Grid.ofRows
private theorem box30129_11_gram29_run0_eq : (box30129_11_gram21_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_11_gram29_run0 := by decide +kernel

private theorem box30129_11_gram29_run : box30129_11_gram21_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_11_gram29_run0 :=
  box30129_11_gram29_run0_eq

private def box30129_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram29_run0 0 0 2 8 (-190567104879468) false).map Grid.toRows)
private def box30129_11_gram29_left : Option (Grid 12) := box30129_11_gram29_leftRows.map Grid.ofRows
private theorem box30129_11_gram29_left_eq : splitChild? row30129Orientation.signs box30129_11_gram29_run0 0 0 2 8 (-190567104879468) false = box30129_11_gram29_left := by decide +kernel

private def box30129_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram29_run0 0 0 2 8 (-190567104879468) true).map Grid.toRows)
private def box30129_11_gram29_right : Option (Grid 12) := box30129_11_gram29_rightRows.map Grid.ofRows
private theorem box30129_11_gram29_right_eq : splitChild? row30129Orientation.signs box30129_11_gram29_run0 0 0 2 8 (-190567104879468) true = box30129_11_gram29_right := by decide +kernel

private def box30129_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram29_left.bind (run row30129Orientation.signs 32 0xb2a8b286a265a6b1ba6161ba61b861a8b1a686b581b5ba85a685b185b19465828562a6b861a886b581b5b4856582856286526152a6b886b56582856286b5658286b56582865286b5a68265828652))).map Grid.toRows)
private def box30129_11_gram30_run0 : Option (Grid 12) := box30129_11_gram30_run0Rows.map Grid.ofRows
private theorem box30129_11_gram30_run0_eq : (box30129_11_gram29_left.bind (run row30129Orientation.signs 32 0xb2a8b286a265a6b1ba6161ba61b861a8b1a686b581b5ba85a685b185b19465828562a6b861a886b581b5b4856582856286526152a6b886b56582856286b5658286b56582865286b5a68265828652)) = box30129_11_gram30_run0 := by decide +kernel

private def box30129_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram30_run0.bind (run row30129Orientation.signs 7 0xb2a8b286a265a6b1ba6161ba61b8))).map Grid.toRows)
private def box30129_11_gram30_run32 : Option (Grid 12) := box30129_11_gram30_run32Rows.map Grid.ofRows
private theorem box30129_11_gram30_run32_eq : (box30129_11_gram30_run0.bind (run row30129Orientation.signs 7 0xb2a8b286a265a6b1ba6161ba61b8)) = box30129_11_gram30_run32 := by decide +kernel

private theorem box30129_11_gram30_run : box30129_11_gram29_left.bind (run row30129Orientation.signs 39 0xb2a8b286a265a6b1ba6161ba61b861a8b1a686b581b5ba85a685b185b19465828562a6b861a886b581b5b4856582856286526152a6b886b56582856286b5658286b56582865286b5a68265828652) = box30129_11_gram30_run32 :=
  run_from_eq row30129Orientation.signs 32 7 0xb2a8b286a265a6b1ba6161ba61b861a8b1a686b581b5ba85a685b185b19465828562a6b861a886b581b5b4856582856286526152a6b886b56582856286b5658286b56582865286b5a68265828652 box30129_11_gram30_run0_eq (box30129_11_gram30_run32_eq)

def box30129_11_gram30 : Tree 12 := .close 39 0xb2a8b286a265a6b1ba6161ba61b861a8b1a686b581b5ba85a685b185b19465828562a6b861a886b581b5b4856582856286526152a6b886b56582856286b5658286b56582865286b5a68265828652
private theorem box30129_11_gram30_checked : box30129_11_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram30_run (by decide +kernel)

private def box30129_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram29_right.bind (run row30129Orientation.signs 32 0x615265b861b8b5a881b686b1ba61a6b8a1658165b19465826152a6b186b161baa6b8b1a686b5b465a165816565826152a6b186b1b165a1658165658286526152a6b1645161baa6b864b8b1a686b56582865261526142a6b864b886b5a68521546582865242b886b5b2656582425186b52194a6826582865242b8b2a886b5a285b2656582))).map Grid.toRows)
private def box30129_11_gram31_run0 : Option (Grid 12) := box30129_11_gram31_run0Rows.map Grid.ofRows
private theorem box30129_11_gram31_run0_eq : (box30129_11_gram29_right.bind (run row30129Orientation.signs 32 0x615265b861b8b5a881b686b1ba61a6b8a1658165b19465826152a6b186b161baa6b8b1a686b5b465a165816565826152a6b186b1b165a1658165658286526152a6b1645161baa6b864b8b1a686b56582865261526142a6b864b886b5a68521546582865242b886b5b2656582425186b52194a6826582865242b8b2a886b5a285b2656582)) = box30129_11_gram31_run0 := by decide +kernel

private def box30129_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram31_run0.bind (run row30129Orientation.signs 32 0x615265b861b8b5a881b686b1ba61a6b8a1658165b19465826152a6b186b161baa6b8b1a686b5b465a165816565826152a6b186b1b165a1658165658286526152a6b16451))).map Grid.toRows)
private def box30129_11_gram31_run32 : Option (Grid 12) := box30129_11_gram31_run32Rows.map Grid.ofRows
private theorem box30129_11_gram31_run32_eq : (box30129_11_gram31_run0.bind (run row30129Orientation.signs 32 0x615265b861b8b5a881b686b1ba61a6b8a1658165b19465826152a6b186b161baa6b8b1a686b5b465a165816565826152a6b186b1b165a1658165658286526152a6b16451)) = box30129_11_gram31_run32 := by decide +kernel

private def box30129_11_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram31_run32.bind (run row30129Orientation.signs 2 0x615265b8))).map Grid.toRows)
private def box30129_11_gram31_run64 : Option (Grid 12) := box30129_11_gram31_run64Rows.map Grid.ofRows
private theorem box30129_11_gram31_run64_eq : (box30129_11_gram31_run32.bind (run row30129Orientation.signs 2 0x615265b8)) = box30129_11_gram31_run64 := by decide +kernel

private theorem box30129_11_gram31_run : box30129_11_gram29_right.bind (run row30129Orientation.signs 66 0x615265b861b8b5a881b686b1ba61a6b8a1658165b19465826152a6b186b161baa6b8b1a686b5b465a165816565826152a6b186b1b165a1658165658286526152a6b1645161baa6b864b8b1a686b56582865261526142a6b864b886b5a68521546582865242b886b5b2656582425186b52194a6826582865242b8b2a886b5a285b2656582) = box30129_11_gram31_run64 :=
  run_from_eq row30129Orientation.signs 32 34 0x615265b861b8b5a881b686b1ba61a6b8a1658165b19465826152a6b186b161baa6b8b1a686b5b465a165816565826152a6b186b1b165a1658165658286526152a6b1645161baa6b864b8b1a686b56582865261526142a6b864b886b5a68521546582865242b886b5b2656582425186b52194a6826582865242b8b2a886b5a285b2656582 box30129_11_gram31_run0_eq (run_from_eq row30129Orientation.signs 32 2 0x615265b861b8b5a881b686b1ba61a6b8a1658165b19465826152a6b186b161baa6b8b1a686b5b465a165816565826152a6b186b1b165a1658165658286526152a6b16451 box30129_11_gram31_run32_eq (box30129_11_gram31_run64_eq))

def box30129_11_gram31 : Tree 12 := .close 66 0x615265b861b8b5a881b686b1ba61a6b8a1658165b19465826152a6b186b161baa6b8b1a686b5b465a165816565826152a6b186b1b165a1658165658286526152a6b1645161baa6b864b8b1a686b56582865261526142a6b864b886b5a68521546582865242b886b5b2656582425186b52194a6826582865242b8b2a886b5a285b2656582
private theorem box30129_11_gram31_checked : box30129_11_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram31_run (by decide +kernel)

def box30129_11_gram29 : Tree 12 := .split 3 0xb194b4859154 2 8 (-190567104879468) box30129_11_gram30 box30129_11_gram31
private theorem box30129_11_gram29_checked : box30129_11_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram29_run box30129_11_gram29_left_eq box30129_11_gram29_right_eq box30129_11_gram30_checked box30129_11_gram31_checked

def box30129_11_gram21 : Tree 12 := .split 5 0xba85a285b18565828652 4 5 (95243459325047) box30129_11_gram22 box30129_11_gram29
private theorem box30129_11_gram21_checked : box30129_11_gram21.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram21_run box30129_11_gram21_left_eq box30129_11_gram21_right_eq box30129_11_gram22_checked box30129_11_gram29_checked

def box30129_11_gram19 : Tree 12 := .split 0 0x0 5 8 (-111845513304618) box30129_11_gram20 box30129_11_gram21
theorem box30129_11_gram19_checked : box30129_11_gram19.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram19_run box30129_11_gram19_left_eq box30129_11_gram19_right_eq box30129_11_gram20_checked box30129_11_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
