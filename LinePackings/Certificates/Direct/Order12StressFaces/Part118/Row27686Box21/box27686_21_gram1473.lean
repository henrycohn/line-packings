module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram1473_run : box27686_21_gram1459_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1459_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1459_right

private def box27686_21_gram1473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1459_right 0 0 1 7 (-59244553927813) false).map Grid.toRows)
private def box27686_21_gram1473_left : Option (Grid 12) := box27686_21_gram1473_leftRows.map Grid.ofRows
private theorem box27686_21_gram1473_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1459_right 0 0 1 7 (-59244553927813) false = box27686_21_gram1473_left := by decide +kernel

private def box27686_21_gram1473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1459_right 0 0 1 7 (-59244553927813) true).map Grid.toRows)
private def box27686_21_gram1473_right : Option (Grid 12) := box27686_21_gram1473_rightRows.map Grid.ofRows
private theorem box27686_21_gram1473_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1459_right 0 0 1 7 (-59244553927813) true = box27686_21_gram1473_right := by decide +kernel

private def box27686_21_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1473_left.bind (run row27686Orientation.signs 10 0x9140849398719731403187a39143a37143717031))).map Grid.toRows)
private def box27686_21_gram1474_run0 : Option (Grid 12) := box27686_21_gram1474_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1474_run0_eq : (box27686_21_gram1473_left.bind (run row27686Orientation.signs 10 0x9140849398719731403187a39143a37143717031)) = box27686_21_gram1474_run0 := by decide +kernel

private theorem box27686_21_gram1474_run : box27686_21_gram1473_left.bind (run row27686Orientation.signs 10 0x9140849398719731403187a39143a37143717031) = box27686_21_gram1474_run0 :=
  box27686_21_gram1474_run0_eq

private def box27686_21_gram1474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1474_run0 0 0 1 10 (127608652450449) false).map Grid.toRows)
private def box27686_21_gram1474_left : Option (Grid 12) := box27686_21_gram1474_leftRows.map Grid.ofRows
private theorem box27686_21_gram1474_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1474_run0 0 0 1 10 (127608652450449) false = box27686_21_gram1474_left := by decide +kernel

private def box27686_21_gram1474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1474_run0 0 0 1 10 (127608652450449) true).map Grid.toRows)
private def box27686_21_gram1474_right : Option (Grid 12) := box27686_21_gram1474_rightRows.map Grid.ofRows
private theorem box27686_21_gram1474_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1474_run0 0 0 1 10 (127608652450449) true = box27686_21_gram1474_right := by decide +kernel

private def box27686_21_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1474_left.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198917481939783807387a1b7819840b1988193b183917380738471874190319840b398b794b18491749783807387a190319840819391738471874198409174978387a181939173847198409174978352732173807387a184713270819398408493807384715371984084a787a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_21_gram1475_run0 : Option (Grid 12) := box27686_21_gram1475_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1475_run0_eq : (box27686_21_gram1474_left.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198917481939783807387a1b7819840b1988193b183917380738471874190319840b398b794b18491749783807387a190319840819391738471874198409174978387a181939173847198409174978352732173807387a184713270819398408493807384715371984084a787a380a3a07387a175a1a471a371)) = box27686_21_gram1475_run0 := by decide +kernel

private def box27686_21_gram1475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1475_run0.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198917481939783807387a1b7819840b1988193b183917380738471874190319840b398b794b18491749783807387a190319840819391738471))).map Grid.toRows)
private def box27686_21_gram1475_run32 : Option (Grid 12) := box27686_21_gram1475_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1475_run32_eq : (box27686_21_gram1475_run0.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198917481939783807387a1b7819840b1988193b183917380738471874190319840b398b794b18491749783807387a190319840819391738471)) = box27686_21_gram1475_run32 := by decide +kernel

private def box27686_21_gram1475_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1475_run32.bind (run row27686Orientation.signs 18 0xb562b532b281b398b19852b6b265b184917481939783b2738273917387a1b781b5718471))).map Grid.toRows)
private def box27686_21_gram1475_run64 : Option (Grid 12) := box27686_21_gram1475_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1475_run64_eq : (box27686_21_gram1475_run32.bind (run row27686Orientation.signs 18 0xb562b532b281b398b19852b6b265b184917481939783b2738273917387a1b781b5718471)) = box27686_21_gram1475_run64 := by decide +kernel

private theorem box27686_21_gram1475_run : box27686_21_gram1474_left.bind (run row27686Orientation.signs 82 0xb562b532b281b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198917481939783807387a1b7819840b1988193b183917380738471874190319840b398b794b18491749783807387a190319840819391738471874198409174978387a181939173847198409174978352732173807387a184713270819398408493807384715371984084a787a380a3a07387a175a1a471a371) = box27686_21_gram1475_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0xb562b532b281b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198917481939783807387a1b7819840b1988193b183917380738471874190319840b398b794b18491749783807387a190319840819391738471874198409174978387a181939173847198409174978352732173807387a184713270819398408493807384715371984084a787a380a3a07387a175a1a471a371 box27686_21_gram1475_run0_eq (run_from_eq row27686Orientation.signs 32 18 0xb562b532b281b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198917481939783807387a1b7819840b1988193b183917380738471874190319840b398b794b18491749783807387a190319840819391738471 box27686_21_gram1475_run32_eq (box27686_21_gram1475_run64_eq))

def box27686_21_gram1475 : Tree 12 := .close 82 0xb562b532b281b398b19852b6b265b184917481939783b2738273917387a1b781b571847187419840b398b198917481939783807387a1b7819840b1988193b183917380738471874190319840b398b794b18491749783807387a190319840819391738471874198409174978387a181939173847198409174978352732173807387a184713270819398408493807384715371984084a787a380a3a07387a175a1a471a371
private theorem box27686_21_gram1475_checked : box27686_21_gram1475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1474_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1475_run (by decide +kernel)

private def box27686_21_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1474_right.bind (run row27686Orientation.signs 5 0x84a7807387a175a1a471))).map Grid.toRows)
private def box27686_21_gram1476_run0 : Option (Grid 12) := box27686_21_gram1476_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1476_run0_eq : (box27686_21_gram1474_right.bind (run row27686Orientation.signs 5 0x84a7807387a175a1a471)) = box27686_21_gram1476_run0 := by decide +kernel

private theorem box27686_21_gram1476_run : box27686_21_gram1474_right.bind (run row27686Orientation.signs 5 0x84a7807387a175a1a471) = box27686_21_gram1476_run0 :=
  box27686_21_gram1476_run0_eq

private def box27686_21_gram1476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1476_run0 0 0 3 7 (59533549310976) false).map Grid.toRows)
private def box27686_21_gram1476_left : Option (Grid 12) := box27686_21_gram1476_leftRows.map Grid.ofRows
private theorem box27686_21_gram1476_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1476_run0 0 0 3 7 (59533549310976) false = box27686_21_gram1476_left := by decide +kernel

private def box27686_21_gram1476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1476_run0 0 0 3 7 (59533549310976) true).map Grid.toRows)
private def box27686_21_gram1476_right : Option (Grid 12) := box27686_21_gram1476_rightRows.map Grid.ofRows
private theorem box27686_21_gram1476_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1476_run0 0 0 3 7 (59533549310976) true = box27686_21_gram1476_right := by decide +kernel

private def box27686_21_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1476_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984096b861a581938471a621862198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a3849352736372a37153714371703132709840))).map Grid.toRows)
private def box27686_21_gram1477_run0 : Option (Grid 12) := box27686_21_gram1477_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1477_run0_eq : (box27686_21_gram1476_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984096b861a581938471a621862198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a3849352736372a37153714371703132709840)) = box27686_21_gram1477_run0 := by decide +kernel

private def box27686_21_gram1477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1477_run0.bind (run row27686Orientation.signs 12 0x98b6967186217621984096b861a581938471a62186219840))).map Grid.toRows)
private def box27686_21_gram1477_run32 : Option (Grid 12) := box27686_21_gram1477_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1477_run32_eq : (box27686_21_gram1477_run0.bind (run row27686Orientation.signs 12 0x98b6967186217621984096b861a581938471a62186219840)) = box27686_21_gram1477_run32 := by decide +kernel

private theorem box27686_21_gram1477_run : box27686_21_gram1476_left.bind (run row27686Orientation.signs 44 0x98b6967186217621984096b861a581938471a621862198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a3849352736372a37153714371703132709840) = box27686_21_gram1477_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967186217621984096b861a581938471a621862198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a3849352736372a37153714371703132709840 box27686_21_gram1477_run0_eq (box27686_21_gram1477_run32_eq)

def box27686_21_gram1477 : Tree 12 := .close 44 0x98b6967186217621984096b861a581938471a621862198409740914061a5849381939783a273827321738073a65376539843914390436352847140313270984084a743a787a3849352736372a37153714371703132709840
private theorem box27686_21_gram1477_checked : box27686_21_gram1477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1476_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1477_run (by decide +kernel)

private def box27686_21_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1476_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762196b861a58193a62186219840974061a584939783a2738273817321738073a6537653914390436352847140313270984084a743a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_21_gram1478_run0 : Option (Grid 12) := box27686_21_gram1478_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1478_run0_eq : (box27686_21_gram1476_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762196b861a58193a62186219840974061a584939783a2738273817321738073a6537653914390436352847140313270984084a743a787a352736372a371537170313270)) = box27686_21_gram1478_run0 := by decide +kernel

private def box27686_21_gram1478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1478_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b6637596718621762196b8))).map Grid.toRows)
private def box27686_21_gram1478_run32 : Option (Grid 12) := box27686_21_gram1478_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1478_run32_eq : (box27686_21_gram1478_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b6637596718621762196b8)) = box27686_21_gram1478_run32 := by decide +kernel

private theorem box27686_21_gram1478_run : box27686_21_gram1476_right.bind (run row27686Orientation.signs 41 0x63b996b8b39898b6637596718621762196b861a58193a62186219840974061a584939783a2738273817321738073a6537653914390436352847140313270984084a743a787a352736372a371537170313270) = box27686_21_gram1478_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b6637596718621762196b861a58193a62186219840974061a584939783a2738273817321738073a6537653914390436352847140313270984084a743a787a352736372a371537170313270 box27686_21_gram1478_run0_eq (box27686_21_gram1478_run32_eq)

def box27686_21_gram1478 : Tree 12 := .close 41 0x63b996b8b39898b6637596718621762196b861a58193a62186219840974061a584939783a2738273817321738073a6537653914390436352847140313270984084a743a787a352736372a371537170313270
private theorem box27686_21_gram1478_checked : box27686_21_gram1478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1476_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1478_run (by decide +kernel)

def box27686_21_gram1476 : Tree 12 := .split 5 0x84a7807387a175a1a471 3 7 (59533549310976) box27686_21_gram1477 box27686_21_gram1478
private theorem box27686_21_gram1476_checked : box27686_21_gram1476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1474_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1476_run box27686_21_gram1476_left_eq box27686_21_gram1476_right_eq box27686_21_gram1477_checked box27686_21_gram1478_checked

def box27686_21_gram1474 : Tree 12 := .split 10 0x9140849398719731403187a39143a37143717031 1 10 (127608652450449) box27686_21_gram1475 box27686_21_gram1476
private theorem box27686_21_gram1474_checked : box27686_21_gram1474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1473_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1474_run box27686_21_gram1474_left_eq box27686_21_gram1474_right_eq box27686_21_gram1475_checked box27686_21_gram1476_checked

private def box27686_21_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1473_right.bind (run row27686Orientation.signs 7 0x637250315371327075a143717031))).map Grid.toRows)
private def box27686_21_gram1479_run0 : Option (Grid 12) := box27686_21_gram1479_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1479_run0_eq : (box27686_21_gram1473_right.bind (run row27686Orientation.signs 7 0x637250315371327075a143717031)) = box27686_21_gram1479_run0 := by decide +kernel

private theorem box27686_21_gram1479_run : box27686_21_gram1473_right.bind (run row27686Orientation.signs 7 0x637250315371327075a143717031) = box27686_21_gram1479_run0 :=
  box27686_21_gram1479_run0_eq

private def box27686_21_gram1479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1479_run0 0 0 1 10 (127608652450449) false).map Grid.toRows)
private def box27686_21_gram1479_left : Option (Grid 12) := box27686_21_gram1479_leftRows.map Grid.ofRows
private theorem box27686_21_gram1479_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1479_run0 0 0 1 10 (127608652450449) false = box27686_21_gram1479_left := by decide +kernel

private def box27686_21_gram1479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1479_run0 0 0 1 10 (127608652450449) true).map Grid.toRows)
private def box27686_21_gram1479_right : Option (Grid 12) := box27686_21_gram1479_rightRows.map Grid.ofRows
private theorem box27686_21_gram1479_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1479_run0 0 0 1 10 (127608652450449) true = box27686_21_gram1479_right := by decide +kernel

private def box27686_21_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1479_left.bind (run row27686Orientation.signs 32 0x86b996b861759671862176216175762161a576a2a62161a5a62161a5a621984061a5a62161a58273a62161a5a62161a5a273817321738073a6536352327084a78493978387a17051973150319840527381738073507391435371403184a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_21_gram1480_run0 : Option (Grid 12) := box27686_21_gram1480_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1480_run0_eq : (box27686_21_gram1479_left.bind (run row27686Orientation.signs 32 0x86b996b861759671862176216175762161a576a2a62161a5a62161a5a621984061a5a62161a58273a62161a5a62161a5a273817321738073a6536352327084a78493978387a17051973150319840527381738073507391435371403184a787a387a175a1a471a371)) = box27686_21_gram1480_run0 := by decide +kernel

private def box27686_21_gram1480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1480_run0.bind (run row27686Orientation.signs 20 0x86b996b861759671862176216175762161a576a2a62161a5a62161a5a621984061a5a62161a58273))).map Grid.toRows)
private def box27686_21_gram1480_run32 : Option (Grid 12) := box27686_21_gram1480_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1480_run32_eq : (box27686_21_gram1480_run0.bind (run row27686Orientation.signs 20 0x86b996b861759671862176216175762161a576a2a62161a5a62161a5a621984061a5a62161a58273)) = box27686_21_gram1480_run32 := by decide +kernel

private theorem box27686_21_gram1480_run : box27686_21_gram1479_left.bind (run row27686Orientation.signs 52 0x86b996b861759671862176216175762161a576a2a62161a5a62161a5a621984061a5a62161a58273a62161a5a62161a5a273817321738073a6536352327084a78493978387a17051973150319840527381738073507391435371403184a787a387a175a1a471a371) = box27686_21_gram1480_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b996b861759671862176216175762161a576a2a62161a5a62161a5a621984061a5a62161a58273a62161a5a62161a5a273817321738073a6536352327084a78493978387a17051973150319840527381738073507391435371403184a787a387a175a1a471a371 box27686_21_gram1480_run0_eq (box27686_21_gram1480_run32_eq)

private def box27686_21_gram1480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1480_run32 0 0 3 7 (59533549310976) false).map Grid.toRows)
private def box27686_21_gram1480_left : Option (Grid 12) := box27686_21_gram1480_leftRows.map Grid.ofRows
private theorem box27686_21_gram1480_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1480_run32 0 0 3 7 (59533549310976) false = box27686_21_gram1480_left := by decide +kernel

private def box27686_21_gram1480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1480_run32 0 0 3 7 (59533549310976) true).map Grid.toRows)
private def box27686_21_gram1480_right : Option (Grid 12) := box27686_21_gram1480_rightRows.map Grid.ofRows
private theorem box27686_21_gram1480_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1480_run32 0 0 3 7 (59533549310976) true = box27686_21_gram1480_right := by decide +kernel

private def box27686_21_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1480_left.bind (run row27686Orientation.signs 12 0x826186b996b898b682a3a273817321739671a37186213270))).map Grid.toRows)
private def box27686_21_gram1481_run0 : Option (Grid 12) := box27686_21_gram1481_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1481_run0_eq : (box27686_21_gram1480_left.bind (run row27686Orientation.signs 12 0x826186b996b898b682a3a273817321739671a37186213270)) = box27686_21_gram1481_run0 := by decide +kernel

private theorem box27686_21_gram1481_run : box27686_21_gram1480_left.bind (run row27686Orientation.signs 12 0x826186b996b898b682a3a273817321739671a37186213270) = box27686_21_gram1481_run0 :=
  box27686_21_gram1481_run0_eq

def box27686_21_gram1481 : Tree 12 := .close 12 0x826186b996b898b682a3a273817321739671a37186213270
private theorem box27686_21_gram1481_checked : box27686_21_gram1481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1480_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1481_run (by decide +kernel)

private def box27686_21_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1480_right.bind (run row27686Orientation.signs 16 0x862186b996b898b6617582a3a273817321739671a37182619731862176213270))).map Grid.toRows)
private def box27686_21_gram1482_run0 : Option (Grid 12) := box27686_21_gram1482_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1482_run0_eq : (box27686_21_gram1480_right.bind (run row27686Orientation.signs 16 0x862186b996b898b6617582a3a273817321739671a37182619731862176213270)) = box27686_21_gram1482_run0 := by decide +kernel

private theorem box27686_21_gram1482_run : box27686_21_gram1480_right.bind (run row27686Orientation.signs 16 0x862186b996b898b6617582a3a273817321739671a37182619731862176213270) = box27686_21_gram1482_run0 :=
  box27686_21_gram1482_run0_eq

def box27686_21_gram1482 : Tree 12 := .close 16 0x862186b996b898b6617582a3a273817321739671a37182619731862176213270
private theorem box27686_21_gram1482_checked : box27686_21_gram1482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1480_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1482_run (by decide +kernel)

def box27686_21_gram1480 : Tree 12 := .split 52 0x86b996b861759671862176216175762161a576a2a62161a5a62161a5a621984061a5a62161a58273a62161a5a62161a5a273817321738073a6536352327084a78493978387a17051973150319840527381738073507391435371403184a787a387a175a1a471a371 3 7 (59533549310976) box27686_21_gram1481 box27686_21_gram1482
private theorem box27686_21_gram1480_checked : box27686_21_gram1480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1479_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1480_run box27686_21_gram1480_left_eq box27686_21_gram1480_right_eq box27686_21_gram1481_checked box27686_21_gram1482_checked

private def box27686_21_gram1483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1479_right.bind (run row27686Orientation.signs 32 0x86b998b68261862186b998b68261862186b998b696718261862186b96175967182618621762186b9617596717621617576216175762161a5a62161a5827321737653a6213270984061a5a27321738073a653635270519741973150313270914052739143904353717051403184a743a787a3507387a175a1a471a371))).map Grid.toRows)
private def box27686_21_gram1483_run0 : Option (Grid 12) := box27686_21_gram1483_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1483_run0_eq : (box27686_21_gram1479_right.bind (run row27686Orientation.signs 32 0x86b998b68261862186b998b68261862186b998b696718261862186b96175967182618621762186b9617596717621617576216175762161a5a62161a5827321737653a6213270984061a5a27321738073a653635270519741973150313270914052739143904353717051403184a743a787a3507387a175a1a471a371)) = box27686_21_gram1483_run0 := by decide +kernel

private def box27686_21_gram1483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1483_run0.bind (run row27686Orientation.signs 30 0x86b998b68261862186b998b68261862186b998b696718261862186b96175967182618621762186b9617596717621617576216175762161a5a62161a5))).map Grid.toRows)
private def box27686_21_gram1483_run32 : Option (Grid 12) := box27686_21_gram1483_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1483_run32_eq : (box27686_21_gram1483_run0.bind (run row27686Orientation.signs 30 0x86b998b68261862186b998b68261862186b998b696718261862186b96175967182618621762186b9617596717621617576216175762161a5a62161a5)) = box27686_21_gram1483_run32 := by decide +kernel

private theorem box27686_21_gram1483_run : box27686_21_gram1479_right.bind (run row27686Orientation.signs 62 0x86b998b68261862186b998b68261862186b998b696718261862186b96175967182618621762186b9617596717621617576216175762161a5a62161a5827321737653a6213270984061a5a27321738073a653635270519741973150313270914052739143904353717051403184a743a787a3507387a175a1a471a371) = box27686_21_gram1483_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x86b998b68261862186b998b68261862186b998b696718261862186b96175967182618621762186b9617596717621617576216175762161a5a62161a5827321737653a6213270984061a5a27321738073a653635270519741973150313270914052739143904353717051403184a743a787a3507387a175a1a471a371 box27686_21_gram1483_run0_eq (box27686_21_gram1483_run32_eq)

private def box27686_21_gram1483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1483_run32 0 0 3 7 (59533549310976) false).map Grid.toRows)
private def box27686_21_gram1483_left : Option (Grid 12) := box27686_21_gram1483_leftRows.map Grid.ofRows
private theorem box27686_21_gram1483_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1483_run32 0 0 3 7 (59533549310976) false = box27686_21_gram1483_left := by decide +kernel

private def box27686_21_gram1483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1483_run32 0 0 3 7 (59533549310976) true).map Grid.toRows)
private def box27686_21_gram1483_right : Option (Grid 12) := box27686_21_gram1483_rightRows.map Grid.ofRows
private theorem box27686_21_gram1483_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1483_run32 0 0 3 7 (59533549310976) true = box27686_21_gram1483_right := by decide +kernel

private def box27686_21_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1483_left.bind (run row27686Orientation.signs 20 0x86b996b898b69671973186217621984084a787a382a38493a2738173217380739143a37143713270))).map Grid.toRows)
private def box27686_21_gram1484_run0 : Option (Grid 12) := box27686_21_gram1484_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1484_run0_eq : (box27686_21_gram1483_left.bind (run row27686Orientation.signs 20 0x86b996b898b69671973186217621984084a787a382a38493a2738173217380739143a37143713270)) = box27686_21_gram1484_run0 := by decide +kernel

private theorem box27686_21_gram1484_run : box27686_21_gram1483_left.bind (run row27686Orientation.signs 20 0x86b996b898b69671973186217621984084a787a382a38493a2738173217380739143a37143713270) = box27686_21_gram1484_run0 :=
  box27686_21_gram1484_run0_eq

def box27686_21_gram1484 : Tree 12 := .close 20 0x86b996b898b69671973186217621984084a787a382a38493a2738173217380739143a37143713270
private theorem box27686_21_gram1484_checked : box27686_21_gram1484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1483_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1484_run (by decide +kernel)

private def box27686_21_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1483_right.bind (run row27686Orientation.signs 26 0x86b996b898b6967186217621984086b984a798b6617587a382a38493a2738173217380739671a371826197317031862176213270))).map Grid.toRows)
private def box27686_21_gram1485_run0 : Option (Grid 12) := box27686_21_gram1485_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1485_run0_eq : (box27686_21_gram1483_right.bind (run row27686Orientation.signs 26 0x86b996b898b6967186217621984086b984a798b6617587a382a38493a2738173217380739671a371826197317031862176213270)) = box27686_21_gram1485_run0 := by decide +kernel

private theorem box27686_21_gram1485_run : box27686_21_gram1483_right.bind (run row27686Orientation.signs 26 0x86b996b898b6967186217621984086b984a798b6617587a382a38493a2738173217380739671a371826197317031862176213270) = box27686_21_gram1485_run0 :=
  box27686_21_gram1485_run0_eq

def box27686_21_gram1485 : Tree 12 := .close 26 0x86b996b898b6967186217621984086b984a798b6617587a382a38493a2738173217380739671a371826197317031862176213270
private theorem box27686_21_gram1485_checked : box27686_21_gram1485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1483_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1485_run (by decide +kernel)

def box27686_21_gram1483 : Tree 12 := .split 62 0x86b998b68261862186b998b68261862186b998b696718261862186b96175967182618621762186b9617596717621617576216175762161a5a62161a5827321737653a6213270984061a5a27321738073a653635270519741973150313270914052739143904353717051403184a743a787a3507387a175a1a471a371 3 7 (59533549310976) box27686_21_gram1484 box27686_21_gram1485
private theorem box27686_21_gram1483_checked : box27686_21_gram1483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1479_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1483_run box27686_21_gram1483_left_eq box27686_21_gram1483_right_eq box27686_21_gram1484_checked box27686_21_gram1485_checked

def box27686_21_gram1479 : Tree 12 := .split 7 0x637250315371327075a143717031 1 10 (127608652450449) box27686_21_gram1480 box27686_21_gram1483
private theorem box27686_21_gram1479_checked : box27686_21_gram1479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1473_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1479_run box27686_21_gram1479_left_eq box27686_21_gram1479_right_eq box27686_21_gram1480_checked box27686_21_gram1483_checked

def box27686_21_gram1473 : Tree 12 := .split 0 0x0 1 7 (-59244553927813) box27686_21_gram1474 box27686_21_gram1479
theorem box27686_21_gram1473_checked : box27686_21_gram1473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1459_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1473_run box27686_21_gram1473_left_eq box27686_21_gram1473_right_eq box27686_21_gram1474_checked box27686_21_gram1479_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
