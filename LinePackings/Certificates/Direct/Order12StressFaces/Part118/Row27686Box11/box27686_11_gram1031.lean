module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1030_left.bind (run row27686Orientation.signs 4 0x43a7a471a371a941))).map Grid.toRows)
private def box27686_11_gram1031_run0 : Option (Grid 12) := box27686_11_gram1031_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1031_run0_eq : (box27686_11_gram1030_left.bind (run row27686Orientation.signs 4 0x43a7a471a371a941)) = box27686_11_gram1031_run0 := by decide +kernel

private theorem box27686_11_gram1031_run : box27686_11_gram1030_left.bind (run row27686Orientation.signs 4 0x43a7a471a371a941) = box27686_11_gram1031_run0 :=
  box27686_11_gram1031_run0_eq

private def box27686_11_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1031_run0 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram1031_left : Option (Grid 12) := box27686_11_gram1031_leftRows.map Grid.ofRows
private theorem box27686_11_gram1031_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1031_run0 0 0 3 7 (73918615040905) false = box27686_11_gram1031_left := by decide +kernel

private def box27686_11_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1031_run0 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram1031_right : Option (Grid 12) := box27686_11_gram1031_rightRows.map Grid.ofRows
private theorem box27686_11_gram1031_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1031_run0 0 0 3 7 (73918615040905) true = box27686_11_gram1031_right := by decide +kernel

private def box27686_11_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1031_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_11_gram1032_run0 : Option (Grid 12) := box27686_11_gram1032_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1032_run0_eq : (box27686_11_gram1031_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_11_gram1032_run0 := by decide +kernel

private theorem box27686_11_gram1032_run : box27686_11_gram1031_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_11_gram1032_run0 :=
  box27686_11_gram1032_run0_eq

private def box27686_11_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1032_run0 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram1032_left : Option (Grid 12) := box27686_11_gram1032_leftRows.map Grid.ofRows
private theorem box27686_11_gram1032_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1032_run0 0 0 1 7 (-54488759318378) false = box27686_11_gram1032_left := by decide +kernel

private def box27686_11_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1032_run0 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram1032_right : Option (Grid 12) := box27686_11_gram1032_rightRows.map Grid.ofRows
private theorem box27686_11_gram1032_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1032_run0 0 0 1 7 (-54488759318378) true = box27686_11_gram1032_right := by decide +kernel

private def box27686_11_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1032_left.bind (run row27686Orientation.signs 32 0xb3988193917384719031984091749783807387a18193917384719174978387a1819391739174978387a187419840819384719840807387a184718193984084938471874198a084a0a940914084938073987197314031327087a3a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_11_gram1033_run0 : Option (Grid 12) := box27686_11_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1033_run0_eq : (box27686_11_gram1032_left.bind (run row27686Orientation.signs 32 0xb3988193917384719031984091749783807387a18193917384719174978387a1819391739174978387a187419840819384719840807387a184718193984084938471874198a084a0a940914084938073987197314031327087a3a0739143a072a471a37143717031)) = box27686_11_gram1033_run0 := by decide +kernel

private def box27686_11_gram1033_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1033_run0.bind (run row27686Orientation.signs 20 0xb3988193917384719031984091749783807387a18193917384719174978387a18193917391749783))).map Grid.toRows)
private def box27686_11_gram1033_run32 : Option (Grid 12) := box27686_11_gram1033_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1033_run32_eq : (box27686_11_gram1033_run0.bind (run row27686Orientation.signs 20 0xb3988193917384719031984091749783807387a18193917384719174978387a18193917391749783)) = box27686_11_gram1033_run32 := by decide +kernel

private theorem box27686_11_gram1033_run : box27686_11_gram1032_left.bind (run row27686Orientation.signs 52 0xb3988193917384719031984091749783807387a18193917384719174978387a1819391739174978387a187419840819384719840807387a184718193984084938471874198a084a0a940914084938073987197314031327087a3a0739143a072a471a37143717031) = box27686_11_gram1033_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb3988193917384719031984091749783807387a18193917384719174978387a1819391739174978387a187419840819384719840807387a184718193984084938471874198a084a0a940914084938073987197314031327087a3a0739143a072a471a37143717031 box27686_11_gram1033_run0_eq (box27686_11_gram1033_run32_eq)

private def box27686_11_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1033_run32 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram1033_left : Option (Grid 12) := box27686_11_gram1033_leftRows.map Grid.ofRows
private theorem box27686_11_gram1033_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1033_run32 0 0 1 10 (124419100516100) false = box27686_11_gram1033_left := by decide +kernel

private def box27686_11_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1033_run32 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram1033_right : Option (Grid 12) := box27686_11_gram1033_rightRows.map Grid.ofRows
private theorem box27686_11_gram1033_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1033_run32 0 0 1 10 (124419100516100) true = box27686_11_gram1033_right := by decide +kernel

private def box27686_11_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1033_left.bind (run row27686Orientation.signs 26 0x52b6b584b573b2735273b781b48185715471537187418490819032709840b19884a77094b1849174b7939783b183807387a175a1))).map Grid.toRows)
private def box27686_11_gram1034_run0 : Option (Grid 12) := box27686_11_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1034_run0_eq : (box27686_11_gram1033_left.bind (run row27686Orientation.signs 26 0x52b6b584b573b2735273b781b48185715471537187418490819032709840b19884a77094b1849174b7939783b183807387a175a1)) = box27686_11_gram1034_run0 := by decide +kernel

private theorem box27686_11_gram1034_run : box27686_11_gram1033_left.bind (run row27686Orientation.signs 26 0x52b6b584b573b2735273b781b48185715471537187418490819032709840b19884a77094b1849174b7939783b183807387a175a1) = box27686_11_gram1034_run0 :=
  box27686_11_gram1034_run0_eq

def box27686_11_gram1034 : Tree 12 := .close 26 0x52b6b584b573b2735273b781b48185715471537187418490819032709840b19884a77094b1849174b7939783b183807387a175a1
private theorem box27686_11_gram1034_checked : box27686_11_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1033_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1034_run (by decide +kernel)

private def box27686_11_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1033_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b56292a0b39852b6b265b2a3b573ba81b781973190319840b398b1989174b793a9839783b183a2735273a073807387a175a1a371874190319840))).map Grid.toRows)
private def box27686_11_gram1035_run0 : Option (Grid 12) := box27686_11_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1035_run0_eq : (box27686_11_gram1033_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b56292a0b39852b6b265b2a3b573ba81b781973190319840b398b1989174b793a9839783b183a2735273a073807387a175a1a371874190319840)) = box27686_11_gram1035_run0 := by decide +kernel

private def box27686_11_gram1035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1035_run0.bind (run row27686Orientation.signs 2 0xb265b573))).map Grid.toRows)
private def box27686_11_gram1035_run32 : Option (Grid 12) := box27686_11_gram1035_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1035_run32_eq : (box27686_11_gram1035_run0.bind (run row27686Orientation.signs 2 0xb265b573)) = box27686_11_gram1035_run32 := by decide +kernel

private theorem box27686_11_gram1035_run : box27686_11_gram1033_right.bind (run row27686Orientation.signs 34 0xb265b573b273b753b792b56292a0b39852b6b265b2a3b573ba81b781973190319840b398b1989174b793a9839783b183a2735273a073807387a175a1a371874190319840) = box27686_11_gram1035_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb265b573b273b753b792b56292a0b39852b6b265b2a3b573ba81b781973190319840b398b1989174b793a9839783b183a2735273a073807387a175a1a371874190319840 box27686_11_gram1035_run0_eq (box27686_11_gram1035_run32_eq)

def box27686_11_gram1035 : Tree 12 := .close 34 0xb265b573b273b753b792b56292a0b39852b6b265b2a3b573ba81b781973190319840b398b1989174b793a9839783b183a2735273a073807387a175a1a371874190319840
private theorem box27686_11_gram1035_checked : box27686_11_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1033_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1035_run (by decide +kernel)

def box27686_11_gram1033 : Tree 12 := .split 52 0xb3988193917384719031984091749783807387a18193917384719174978387a1819391739174978387a187419840819384719840807387a184718193984084938471874198a084a0a940914084938073987197314031327087a3a0739143a072a471a37143717031 1 10 (124419100516100) box27686_11_gram1034 box27686_11_gram1035
private theorem box27686_11_gram1033_checked : box27686_11_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1032_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1033_run box27686_11_gram1033_left_eq box27686_11_gram1033_right_eq box27686_11_gram1034_checked box27686_11_gram1035_checked

private def box27686_11_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1032_right.bind (run row27686Orientation.signs 28 0x5341503198a0a9409140632084932173807354715371973140313270984084a787a380a3a0739143a072607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_11_gram1036_run0 : Option (Grid 12) := box27686_11_gram1036_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1036_run0_eq : (box27686_11_gram1032_right.bind (run row27686Orientation.signs 28 0x5341503198a0a9409140632084932173807354715371973140313270984084a787a380a3a0739143a072607287a175a1a471a37143717031)) = box27686_11_gram1036_run0 := by decide +kernel

private theorem box27686_11_gram1036_run : box27686_11_gram1032_right.bind (run row27686Orientation.signs 28 0x5341503198a0a9409140632084932173807354715371973140313270984084a787a380a3a0739143a072607287a175a1a471a37143717031) = box27686_11_gram1036_run0 :=
  box27686_11_gram1036_run0_eq

private def box27686_11_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1036_run0 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram1036_left : Option (Grid 12) := box27686_11_gram1036_leftRows.map Grid.ofRows
private theorem box27686_11_gram1036_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1036_run0 0 0 1 10 (124419100516100) false = box27686_11_gram1036_left := by decide +kernel

private def box27686_11_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1036_run0 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram1036_right : Option (Grid 12) := box27686_11_gram1036_rightRows.map Grid.ofRows
private theorem box27686_11_gram1036_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1036_run0 0 0 1 10 (124419100516100) true = box27686_11_gram1036_right := by decide +kernel

private def box27686_11_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1036_left.bind (run row27686Orientation.signs 32 0x8621618086b960a996b898b696a561a5827321738073956287a19671a621862192a03270a94096b861a581939783a2738273527321737653635287a1a05170515031a6218621327061a598a381938273a6539843954363529571847154715371705184a0a940984084a7a67587a3a983a2735273a0738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_11_gram1037_run0 : Option (Grid 12) := box27686_11_gram1037_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1037_run0_eq : (box27686_11_gram1036_left.bind (run row27686Orientation.signs 32 0x8621618086b960a996b898b696a561a5827321738073956287a19671a621862192a03270a94096b861a581939783a2738273527321737653635287a1a05170515031a6218621327061a598a381938273a6539843954363529571847154715371705184a0a940984084a7a67587a3a983a2735273a0738073507387a175a1a471a371)) = box27686_11_gram1037_run0 := by decide +kernel

private def box27686_11_gram1037_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1037_run0.bind (run row27686Orientation.signs 32 0x8621618086b960a996b898b696a561a5827321738073956287a19671a621862192a03270a94096b861a581939783a2738273527321737653635287a1a05170515031))).map Grid.toRows)
private def box27686_11_gram1037_run32 : Option (Grid 12) := box27686_11_gram1037_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1037_run32_eq : (box27686_11_gram1037_run0.bind (run row27686Orientation.signs 32 0x8621618086b960a996b898b696a561a5827321738073956287a19671a621862192a03270a94096b861a581939783a2738273527321737653635287a1a05170515031)) = box27686_11_gram1037_run32 := by decide +kernel

private def box27686_11_gram1037_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1037_run32.bind (run row27686Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27686_11_gram1037_run64 : Option (Grid 12) := box27686_11_gram1037_run64Rows.map Grid.ofRows
private theorem box27686_11_gram1037_run64_eq : (box27686_11_gram1037_run32.bind (run row27686Orientation.signs 1 0x8621)) = box27686_11_gram1037_run64 := by decide +kernel

private theorem box27686_11_gram1037_run : box27686_11_gram1036_left.bind (run row27686Orientation.signs 65 0x8621618086b960a996b898b696a561a5827321738073956287a19671a621862192a03270a94096b861a581939783a2738273527321737653635287a1a05170515031a6218621327061a598a381938273a6539843954363529571847154715371705184a0a940984084a7a67587a3a983a2735273a0738073507387a175a1a471a371) = box27686_11_gram1037_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x8621618086b960a996b898b696a561a5827321738073956287a19671a621862192a03270a94096b861a581939783a2738273527321737653635287a1a05170515031a6218621327061a598a381938273a6539843954363529571847154715371705184a0a940984084a7a67587a3a983a2735273a0738073507387a175a1a471a371 box27686_11_gram1037_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x8621618086b960a996b898b696a561a5827321738073956287a19671a621862192a03270a94096b861a581939783a2738273527321737653635287a1a05170515031 box27686_11_gram1037_run32_eq (box27686_11_gram1037_run64_eq))

def box27686_11_gram1037 : Tree 12 := .close 65 0x8621618086b960a996b898b696a561a5827321738073956287a19671a621862192a03270a94096b861a581939783a2738273527321737653635287a1a05170515031a6218621327061a598a381938273a6539843954363529571847154715371705184a0a940984084a7a67587a3a983a2735273a0738073507387a175a1a471a371
private theorem box27686_11_gram1037_checked : box27686_11_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1036_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1037_run (by decide +kernel)

private def box27686_11_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1036_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984096b861a5819382732173a621862184a03270984061a58493819397838273a0738073a653765391439043635253717051403184a0984084a743a787a3a2735273a0738073507387a175a182a1a471a371))).map Grid.toRows)
private def box27686_11_gram1038_run0 : Option (Grid 12) := box27686_11_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1038_run0_eq : (box27686_11_gram1036_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984096b861a5819382732173a621862184a03270984061a58493819397838273a0738073a653765391439043635253717051403184a0984084a743a787a3a2735273a0738073507387a175a182a1a471a371)) = box27686_11_gram1038_run0 := by decide +kernel

private def box27686_11_gram1038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1038_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b66375967186217621984096b861a5819382732173a621862184a0))).map Grid.toRows)
private def box27686_11_gram1038_run32 : Option (Grid 12) := box27686_11_gram1038_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1038_run32_eq : (box27686_11_gram1038_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b66375967186217621984096b861a5819382732173a621862184a0)) = box27686_11_gram1038_run32 := by decide +kernel

private theorem box27686_11_gram1038_run : box27686_11_gram1036_right.bind (run row27686Orientation.signs 49 0x63b996b8b39898b66375967186217621984096b861a5819382732173a621862184a03270984061a58493819397838273a0738073a653765391439043635253717051403184a0984084a743a787a3a2735273a0738073507387a175a182a1a471a371) = box27686_11_gram1038_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b66375967186217621984096b861a5819382732173a621862184a03270984061a58493819397838273a0738073a653765391439043635253717051403184a0984084a743a787a3a2735273a0738073507387a175a182a1a471a371 box27686_11_gram1038_run0_eq (box27686_11_gram1038_run32_eq)

def box27686_11_gram1038 : Tree 12 := .close 49 0x63b996b8b39898b66375967186217621984096b861a5819382732173a621862184a03270984061a58493819397838273a0738073a653765391439043635253717051403184a0984084a743a787a3a2735273a0738073507387a175a182a1a471a371
private theorem box27686_11_gram1038_checked : box27686_11_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1036_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1038_run (by decide +kernel)

def box27686_11_gram1036 : Tree 12 := .split 28 0x5341503198a0a9409140632084932173807354715371973140313270984084a787a380a3a0739143a072607287a175a1a471a37143717031 1 10 (124419100516100) box27686_11_gram1037 box27686_11_gram1038
private theorem box27686_11_gram1036_checked : box27686_11_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1032_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1036_run box27686_11_gram1036_left_eq box27686_11_gram1036_right_eq box27686_11_gram1037_checked box27686_11_gram1038_checked

def box27686_11_gram1032 : Tree 12 := .split 1 0x9230 1 7 (-54488759318378) box27686_11_gram1033 box27686_11_gram1036
private theorem box27686_11_gram1032_checked : box27686_11_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1031_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1032_run box27686_11_gram1032_left_eq box27686_11_gram1032_right_eq box27686_11_gram1033_checked box27686_11_gram1036_checked

private def box27686_11_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1031_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_11_gram1039_run0 : Option (Grid 12) := box27686_11_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1039_run0_eq : (box27686_11_gram1031_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_11_gram1039_run0 := by decide +kernel

private theorem box27686_11_gram1039_run : box27686_11_gram1031_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_11_gram1039_run0 :=
  box27686_11_gram1039_run0_eq

private def box27686_11_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1039_run0 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram1039_left : Option (Grid 12) := box27686_11_gram1039_leftRows.map Grid.ofRows
private theorem box27686_11_gram1039_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1039_run0 0 0 1 7 (-54488759318378) false = box27686_11_gram1039_left := by decide +kernel

private def box27686_11_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1039_run0 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram1039_right : Option (Grid 12) := box27686_11_gram1039_rightRows.map Grid.ofRows
private theorem box27686_11_gram1039_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1039_run0 0 0 1 7 (-54488759318378) true = box27686_11_gram1039_right := by decide +kernel

private def box27686_11_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1039_left.bind (run row27686Orientation.signs 32 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b398917481939783917387a184718741903198409174819397839173807387a184718741917481939783917387a1917481939783917387a1874191748193978391738471874184a091749783807387a1874184a08193807387a198408493819398a084a0a9402173807353714031327084a787a3a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_11_gram1040_run0 : Option (Grid 12) := box27686_11_gram1040_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1040_run0_eq : (box27686_11_gram1039_left.bind (run row27686Orientation.signs 32 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b398917481939783917387a184718741903198409174819397839173807387a184718741917481939783917387a1917481939783917387a1874191748193978391738471874184a091749783807387a1874184a08193807387a198408493819398a084a0a9402173807353714031327084a787a3a0739143a07275a1a471a37143717031)) = box27686_11_gram1040_run0 := by decide +kernel

private def box27686_11_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1040_run0.bind (run row27686Orientation.signs 32 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b398917481939783917387a184718741903198409174819397839173807387a184718741917481939783917387a1917481939783917387a1874191748193978391738471))).map Grid.toRows)
private def box27686_11_gram1040_run32 : Option (Grid 12) := box27686_11_gram1040_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1040_run32_eq : (box27686_11_gram1040_run0.bind (run row27686Orientation.signs 32 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b398917481939783917387a184718741903198409174819397839173807387a184718741917481939783917387a1917481939783917387a1874191748193978391738471)) = box27686_11_gram1040_run32 := by decide +kernel

private def box27686_11_gram1040_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1040_run32.bind (run row27686Orientation.signs 30 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b3989174))).map Grid.toRows)
private def box27686_11_gram1040_run64 : Option (Grid 12) := box27686_11_gram1040_run64Rows.map Grid.ofRows
private theorem box27686_11_gram1040_run64_eq : (box27686_11_gram1040_run32.bind (run row27686Orientation.signs 30 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b3989174)) = box27686_11_gram1040_run64 := by decide +kernel

private theorem box27686_11_gram1040_run : box27686_11_gram1039_left.bind (run row27686Orientation.signs 94 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b398917481939783917387a184718741903198409174819397839173807387a184718741917481939783917387a1917481939783917387a1874191748193978391738471874184a091749783807387a1874184a08193807387a198408493819398a084a0a9402173807353714031327084a787a3a0739143a07275a1a471a37143717031) = box27686_11_gram1040_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b398917481939783917387a184718741903198409174819397839173807387a184718741917481939783917387a1917481939783917387a1874191748193978391738471874184a091749783807387a1874184a08193807387a198408493819398a084a0a9402173807353714031327084a787a3a0739143a07275a1a471a37143717031 box27686_11_gram1040_run0_eq (run_from_eq row27686Orientation.signs 32 30 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b398917481939783917387a184718741903198409174819397839173807387a184718741917481939783917387a1917481939783917387a1874191748193978391738471 box27686_11_gram1040_run32_eq (box27686_11_gram1040_run64_eq))

private def box27686_11_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1040_run64 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram1040_left : Option (Grid 12) := box27686_11_gram1040_leftRows.map Grid.ofRows
private theorem box27686_11_gram1040_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1040_run64 0 0 1 10 (124419100516100) false = box27686_11_gram1040_left := by decide +kernel

private def box27686_11_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1040_run64 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram1040_right : Option (Grid 12) := box27686_11_gram1040_rightRows.map Grid.ofRows
private theorem box27686_11_gram1040_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1040_run64 0 0 1 10 (124419100516100) true = box27686_11_gram1040_right := by decide +kernel

private def box27686_11_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1040_left.bind (run row27686Orientation.signs 6 0x409884a7a487807387a1a471))).map Grid.toRows)
private def box27686_11_gram1041_run0 : Option (Grid 12) := box27686_11_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1041_run0_eq : (box27686_11_gram1040_left.bind (run row27686Orientation.signs 6 0x409884a7a487807387a1a471)) = box27686_11_gram1041_run0 := by decide +kernel

private theorem box27686_11_gram1041_run : box27686_11_gram1040_left.bind (run row27686Orientation.signs 6 0x409884a7a487807387a1a471) = box27686_11_gram1041_run0 :=
  box27686_11_gram1041_run0_eq

def box27686_11_gram1041 : Tree 12 := .close 6 0x409884a7a487807387a1a471
private theorem box27686_11_gram1041_checked : box27686_11_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1040_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1041_run (by decide +kernel)

private def box27686_11_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1040_right.bind (run row27686Orientation.signs 22 0xb1626152b281b19882a752b6b265b184917481939783b27382735273917387a175a1b781b571874184909840))).map Grid.toRows)
private def box27686_11_gram1042_run0 : Option (Grid 12) := box27686_11_gram1042_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1042_run0_eq : (box27686_11_gram1040_right.bind (run row27686Orientation.signs 22 0xb1626152b281b19882a752b6b265b184917481939783b27382735273917387a175a1b781b571874184909840)) = box27686_11_gram1042_run0 := by decide +kernel

private theorem box27686_11_gram1042_run : box27686_11_gram1040_right.bind (run row27686Orientation.signs 22 0xb1626152b281b19882a752b6b265b184917481939783b27382735273917387a175a1b781b571874184909840) = box27686_11_gram1042_run0 :=
  box27686_11_gram1042_run0_eq

def box27686_11_gram1042 : Tree 12 := .close 22 0xb1626152b281b19882a752b6b265b184917481939783b27382735273917387a175a1b781b571874184909840
private theorem box27686_11_gram1042_checked : box27686_11_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1040_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1042_run (by decide +kernel)

def box27686_11_gram1040 : Tree 12 := .split 94 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b398917481939783917387a184718741903198409174819397839173807387a184718741917481939783917387a1917481939783917387a1874191748193978391738471874184a091749783807387a1874184a08193807387a198408493819398a084a0a9402173807353714031327084a787a3a0739143a07275a1a471a37143717031 1 10 (124419100516100) box27686_11_gram1041 box27686_11_gram1042
private theorem box27686_11_gram1040_checked : box27686_11_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1039_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1040_run box27686_11_gram1040_left_eq box27686_11_gram1040_right_eq box27686_11_gram1041_checked box27686_11_gram1042_checked

private def box27686_11_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1039_right.bind (run row27686Orientation.signs 24 0x8193984084a0807387a181939840849384a098402173807391434031327084a743a787a3a073a072a471a37143717031))).map Grid.toRows)
private def box27686_11_gram1043_run0 : Option (Grid 12) := box27686_11_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1043_run0_eq : (box27686_11_gram1039_right.bind (run row27686Orientation.signs 24 0x8193984084a0807387a181939840849384a098402173807391434031327084a743a787a3a073a072a471a37143717031)) = box27686_11_gram1043_run0 := by decide +kernel

private theorem box27686_11_gram1043_run : box27686_11_gram1039_right.bind (run row27686Orientation.signs 24 0x8193984084a0807387a181939840849384a098402173807391434031327084a743a787a3a073a072a471a37143717031) = box27686_11_gram1043_run0 :=
  box27686_11_gram1043_run0_eq

private def box27686_11_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1043_run0 0 0 1 10 (124419100516100) false).map Grid.toRows)
private def box27686_11_gram1043_left : Option (Grid 12) := box27686_11_gram1043_leftRows.map Grid.ofRows
private theorem box27686_11_gram1043_left_eq : splitChild? row27686Orientation.signs box27686_11_gram1043_run0 0 0 1 10 (124419100516100) false = box27686_11_gram1043_left := by decide +kernel

private def box27686_11_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram1043_run0 0 0 1 10 (124419100516100) true).map Grid.toRows)
private def box27686_11_gram1043_right : Option (Grid 12) := box27686_11_gram1043_rightRows.map Grid.ofRows
private theorem box27686_11_gram1043_right_eq : splitChild? row27686Orientation.signs box27686_11_gram1043_run0 0 0 1 10 (124419100516100) true = box27686_11_gram1043_right := by decide +kernel

private def box27686_11_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1043_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b792b781b398b297b265b18487a192a0a9409840b59781939173b78195718471874197319031b1849174b7939783b183807387a1b398849381935273917384715371984043a79174a9839783a273a073807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_11_gram1044_run0 : Option (Grid 12) := box27686_11_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1044_run0_eq : (box27686_11_gram1043_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b792b781b398b297b265b18487a192a0a9409840b59781939173b78195718471874197319031b1849174b7939783b183807387a1b398849381935273917384715371984043a79174a9839783a273a073807387a175a184a1a471a371)) = box27686_11_gram1044_run0 := by decide +kernel

private def box27686_11_gram1044_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1044_run0.bind (run row27686Orientation.signs 17 0x52b6b573b273b792b781b398b297b265b18487a192a0a9409840b59781939173b781))).map Grid.toRows)
private def box27686_11_gram1044_run32 : Option (Grid 12) := box27686_11_gram1044_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1044_run32_eq : (box27686_11_gram1044_run0.bind (run row27686Orientation.signs 17 0x52b6b573b273b792b781b398b297b265b18487a192a0a9409840b59781939173b781)) = box27686_11_gram1044_run32 := by decide +kernel

private theorem box27686_11_gram1044_run : box27686_11_gram1043_left.bind (run row27686Orientation.signs 49 0x52b6b573b273b792b781b398b297b265b18487a192a0a9409840b59781939173b78195718471874197319031b1849174b7939783b183807387a1b398849381935273917384715371984043a79174a9839783a273a073807387a175a184a1a471a371) = box27686_11_gram1044_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6b573b273b792b781b398b297b265b18487a192a0a9409840b59781939173b78195718471874197319031b1849174b7939783b183807387a1b398849381935273917384715371984043a79174a9839783a273a073807387a175a184a1a471a371 box27686_11_gram1044_run0_eq (box27686_11_gram1044_run32_eq)

def box27686_11_gram1044 : Tree 12 := .close 49 0x52b6b573b273b792b781b398b297b265b18487a192a0a9409840b59781939173b78195718471874197319031b1849174b7939783b183807387a1b398849381935273917384715371984043a79174a9839783a273a073807387a175a184a1a471a371
private theorem box27686_11_gram1044_checked : box27686_11_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1043_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1044_run (by decide +kernel)

private def box27686_11_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1043_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718621762196b861a57692a621862196b861a5a621862161a5a65363526372984076929571847192a0a94082a797838273807387a1a05197315031819352735073914390435371403143a721a7a983a27375a1a471a371))).map Grid.toRows)
private def box27686_11_gram1045_run0 : Option (Grid 12) := box27686_11_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_11_gram1045_run0_eq : (box27686_11_gram1043_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718621762196b861a57692a621862196b861a5a621862161a5a65363526372984076929571847192a0a94082a797838273807387a1a05197315031819352735073914390435371403143a721a7a983a27375a1a471a371)) = box27686_11_gram1045_run0 := by decide +kernel

private def box27686_11_gram1045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram1045_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b69675637596718621762196b861a57692a621862196b861a5a6218621))).map Grid.toRows)
private def box27686_11_gram1045_run32 : Option (Grid 12) := box27686_11_gram1045_run32Rows.map Grid.ofRows
private theorem box27686_11_gram1045_run32_eq : (box27686_11_gram1045_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b69675637596718621762196b861a57692a621862196b861a5a6218621)) = box27686_11_gram1045_run32 := by decide +kernel

private theorem box27686_11_gram1045_run : box27686_11_gram1043_right.bind (run row27686Orientation.signs 50 0x63b996b8b39898b69675637596718621762196b861a57692a621862196b861a5a621862161a5a65363526372984076929571847192a0a94082a797838273807387a1a05197315031819352735073914390435371403143a721a7a983a27375a1a471a371) = box27686_11_gram1045_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b69675637596718621762196b861a57692a621862196b861a5a621862161a5a65363526372984076929571847192a0a94082a797838273807387a1a05197315031819352735073914390435371403143a721a7a983a27375a1a471a371 box27686_11_gram1045_run0_eq (box27686_11_gram1045_run32_eq)

def box27686_11_gram1045 : Tree 12 := .close 50 0x63b996b8b39898b69675637596718621762196b861a57692a621862196b861a5a621862161a5a65363526372984076929571847192a0a94082a797838273807387a1a05197315031819352735073914390435371403143a721a7a983a27375a1a471a371
private theorem box27686_11_gram1045_checked : box27686_11_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1043_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram1045_run (by decide +kernel)

def box27686_11_gram1043 : Tree 12 := .split 24 0x8193984084a0807387a181939840849384a098402173807391434031327084a743a787a3a073a072a471a37143717031 1 10 (124419100516100) box27686_11_gram1044 box27686_11_gram1045
private theorem box27686_11_gram1043_checked : box27686_11_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1039_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1043_run box27686_11_gram1043_left_eq box27686_11_gram1043_right_eq box27686_11_gram1044_checked box27686_11_gram1045_checked

def box27686_11_gram1039 : Tree 12 := .split 1 0x9230 1 7 (-54488759318378) box27686_11_gram1040 box27686_11_gram1043
private theorem box27686_11_gram1039_checked : box27686_11_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1031_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1039_run box27686_11_gram1039_left_eq box27686_11_gram1039_right_eq box27686_11_gram1040_checked box27686_11_gram1043_checked

def box27686_11_gram1031 : Tree 12 := .split 4 0x43a7a471a371a941 3 7 (73918615040905) box27686_11_gram1032 box27686_11_gram1039
theorem box27686_11_gram1031_checked : box27686_11_gram1031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram1030_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram1031_run box27686_11_gram1031_left_eq box27686_11_gram1031_right_eq box27686_11_gram1032_checked box27686_11_gram1039_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
