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
private theorem box27686_23_gram1182_run : box27686_23_gram1181_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1181_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1181_left

private def box27686_23_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1181_left 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram1182_left : Option (Grid 12) := box27686_23_gram1182_leftRows.map Grid.ofRows
private theorem box27686_23_gram1182_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1181_left 0 0 1 10 (94359057447178) false = box27686_23_gram1182_left := by decide +kernel

private def box27686_23_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1181_left 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram1182_right : Option (Grid 12) := box27686_23_gram1182_rightRows.map Grid.ofRows
private theorem box27686_23_gram1182_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1181_left 0 0 1 10 (94359057447178) true = box27686_23_gram1182_right := by decide +kernel

private theorem box27686_23_gram1183_run : box27686_23_gram1182_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1182_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1182_left

private def box27686_23_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1182_left 0 0 3 7 (78023174260863) false).map Grid.toRows)
private def box27686_23_gram1183_left : Option (Grid 12) := box27686_23_gram1183_leftRows.map Grid.ofRows
private theorem box27686_23_gram1183_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1182_left 0 0 3 7 (78023174260863) false = box27686_23_gram1183_left := by decide +kernel

private def box27686_23_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1182_left 0 0 3 7 (78023174260863) true).map Grid.toRows)
private def box27686_23_gram1183_right : Option (Grid 12) := box27686_23_gram1183_rightRows.map Grid.ofRows
private theorem box27686_23_gram1183_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1182_left 0 0 3 7 (78023174260863) true = box27686_23_gram1183_right := by decide +kernel

private def box27686_23_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1183_left.bind (run row27686Orientation.signs 29 0x819791749783817387a18791973171949174819397839173817387a19871973187318193978391739810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_23_gram1184_run0 : Option (Grid 12) := box27686_23_gram1184_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1184_run0_eq : (box27686_23_gram1183_left.bind (run row27686Orientation.signs 29 0x819791749783817387a18791973171949174819397839173817387a19871973187318193978391739810917497839830807387a187a3a3717031)) = box27686_23_gram1184_run0 := by decide +kernel

private theorem box27686_23_gram1184_run : box27686_23_gram1183_left.bind (run row27686Orientation.signs 29 0x819791749783817387a18791973171949174819397839173817387a19871973187318193978391739810917497839830807387a187a3a3717031) = box27686_23_gram1184_run0 :=
  box27686_23_gram1184_run0_eq

def box27686_23_gram1184 : Tree 12 := .close 29 0x819791749783817387a18791973171949174819397839173817387a19871973187318193978391739810917497839830807387a187a3a3717031
private theorem box27686_23_gram1184_checked : box27686_23_gram1184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1183_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1184_run (by decide +kernel)

private def box27686_23_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1183_right.bind (run row27686Orientation.signs 17 0x917497839183817387a18731981081939173917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_23_gram1185_run0 : Option (Grid 12) := box27686_23_gram1185_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1185_run0_eq : (box27686_23_gram1183_right.bind (run row27686Orientation.signs 17 0x917497839183817387a18731981081939173917497839830807387a187a3a3717031)) = box27686_23_gram1185_run0 := by decide +kernel

private theorem box27686_23_gram1185_run : box27686_23_gram1183_right.bind (run row27686Orientation.signs 17 0x917497839183817387a18731981081939173917497839830807387a187a3a3717031) = box27686_23_gram1185_run0 :=
  box27686_23_gram1185_run0_eq

def box27686_23_gram1185 : Tree 12 := .close 17 0x917497839183817387a18731981081939173917497839830807387a187a3a3717031
private theorem box27686_23_gram1185_checked : box27686_23_gram1185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1183_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1185_run (by decide +kernel)

def box27686_23_gram1183 : Tree 12 := .split 0 0x0 3 7 (78023174260863) box27686_23_gram1184 box27686_23_gram1185
private theorem box27686_23_gram1183_checked : box27686_23_gram1183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1182_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1183_run box27686_23_gram1183_left_eq box27686_23_gram1183_right_eq box27686_23_gram1184_checked box27686_23_gram1185_checked

private def box27686_23_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1182_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_23_gram1186_run0 : Option (Grid 12) := box27686_23_gram1186_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1186_run0_eq : (box27686_23_gram1182_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_23_gram1186_run0 := by decide +kernel

private theorem box27686_23_gram1186_run : box27686_23_gram1182_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_23_gram1186_run0 :=
  box27686_23_gram1186_run0_eq

private def box27686_23_gram1186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1186_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
private def box27686_23_gram1186_left : Option (Grid 12) := box27686_23_gram1186_leftRows.map Grid.ofRows
private theorem box27686_23_gram1186_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1186_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1186_left := by decide +kernel

private def box27686_23_gram1186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1186_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
private def box27686_23_gram1186_right : Option (Grid 12) := box27686_23_gram1186_rightRows.map Grid.ofRows
private theorem box27686_23_gram1186_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1186_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1186_right := by decide +kernel

private def box27686_23_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1186_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031))).map Grid.toRows)
private def box27686_23_gram1187_run0 : Option (Grid 12) := box27686_23_gram1187_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1187_run0_eq : (box27686_23_gram1186_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031)) = box27686_23_gram1187_run0 := by decide +kernel

private theorem box27686_23_gram1187_run : box27686_23_gram1186_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031) = box27686_23_gram1187_run0 :=
  box27686_23_gram1187_run0_eq

private def box27686_23_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1187_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram1187_left : Option (Grid 12) := box27686_23_gram1187_leftRows.map Grid.ofRows
private theorem box27686_23_gram1187_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1187_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram1187_left := by decide +kernel

private def box27686_23_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1187_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram1187_right : Option (Grid 12) := box27686_23_gram1187_rightRows.map Grid.ofRows
private theorem box27686_23_gram1187_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1187_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram1187_right := by decide +kernel

private def box27686_23_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1187_left.bind (run row27686Orientation.signs 32 0x9187719491748793819397839873917387a187919731917481939783917387a18741917481939783987391738471874197319174978387a184a18741849381939843847198a084a08490a940a983807387a198719731403187a3a0739143a4718471a37143717031))).map Grid.toRows)
private def box27686_23_gram1188_run0 : Option (Grid 12) := box27686_23_gram1188_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1188_run0_eq : (box27686_23_gram1187_left.bind (run row27686Orientation.signs 32 0x9187719491748793819397839873917387a187919731917481939783917387a18741917481939783987391738471874197319174978387a184a18741849381939843847198a084a08490a940a983807387a198719731403187a3a0739143a4718471a37143717031)) = box27686_23_gram1188_run0 := by decide +kernel

private def box27686_23_gram1188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1188_run0.bind (run row27686Orientation.signs 20 0x9187719491748793819397839873917387a187919731917481939783917387a18741917481939783))).map Grid.toRows)
private def box27686_23_gram1188_run32 : Option (Grid 12) := box27686_23_gram1188_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1188_run32_eq : (box27686_23_gram1188_run0.bind (run row27686Orientation.signs 20 0x9187719491748793819397839873917387a187919731917481939783917387a18741917481939783)) = box27686_23_gram1188_run32 := by decide +kernel

private theorem box27686_23_gram1188_run : box27686_23_gram1187_left.bind (run row27686Orientation.signs 52 0x9187719491748793819397839873917387a187919731917481939783917387a18741917481939783987391738471874197319174978387a184a18741849381939843847198a084a08490a940a983807387a198719731403187a3a0739143a4718471a37143717031) = box27686_23_gram1188_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x9187719491748793819397839873917387a187919731917481939783917387a18741917481939783987391738471874197319174978387a184a18741849381939843847198a084a08490a940a983807387a198719731403187a3a0739143a4718471a37143717031 box27686_23_gram1188_run0_eq (box27686_23_gram1188_run32_eq)

def box27686_23_gram1188 : Tree 12 := .close 52 0x9187719491748793819397839873917387a187919731917481939783917387a18741917481939783987391738471874197319174978387a184a18741849381939843847198a084a08490a940a983807387a198719731403187a3a0739143a4718471a37143717031
private theorem box27686_23_gram1188_checked : box27686_23_gram1188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1187_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1188_run (by decide +kernel)

private def box27686_23_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1187_right.bind (run row27686Orientation.signs 32 0x9174978387a181939173984091749783807387a1819391739174978387a18193984084a0807387a1849381939840849384a080734031984084a787a380a3a0739143a07287a1a4718471a371637143717031))).map Grid.toRows)
private def box27686_23_gram1189_run0 : Option (Grid 12) := box27686_23_gram1189_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1189_run0_eq : (box27686_23_gram1187_right.bind (run row27686Orientation.signs 32 0x9174978387a181939173984091749783807387a1819391739174978387a18193984084a0807387a1849381939840849384a080734031984084a787a380a3a0739143a07287a1a4718471a371637143717031)) = box27686_23_gram1189_run0 := by decide +kernel

private def box27686_23_gram1189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1189_run0.bind (run row27686Orientation.signs 9 0x9174978387a1819391739840917497838073))).map Grid.toRows)
private def box27686_23_gram1189_run32 : Option (Grid 12) := box27686_23_gram1189_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1189_run32_eq : (box27686_23_gram1189_run0.bind (run row27686Orientation.signs 9 0x9174978387a1819391739840917497838073)) = box27686_23_gram1189_run32 := by decide +kernel

private theorem box27686_23_gram1189_run : box27686_23_gram1187_right.bind (run row27686Orientation.signs 41 0x9174978387a181939173984091749783807387a1819391739174978387a18193984084a0807387a1849381939840849384a080734031984084a787a380a3a0739143a07287a1a4718471a371637143717031) = box27686_23_gram1189_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x9174978387a181939173984091749783807387a1819391739174978387a18193984084a0807387a1849381939840849384a080734031984084a787a380a3a0739143a07287a1a4718471a371637143717031 box27686_23_gram1189_run0_eq (box27686_23_gram1189_run32_eq)

private def box27686_23_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1189_run32 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1189_left : Option (Grid 12) := box27686_23_gram1189_leftRows.map Grid.ofRows
private theorem box27686_23_gram1189_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1189_run32 0 0 1 10 (105745263104631) false = box27686_23_gram1189_left := by decide +kernel

private def box27686_23_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1189_run32 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1189_right : Option (Grid 12) := box27686_23_gram1189_rightRows.map Grid.ofRows
private theorem box27686_23_gram1189_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1189_run32 0 0 1 10 (105745263104631) true = box27686_23_gram1189_right := by decide +kernel

private def box27686_23_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1189_left.bind (run row27686Orientation.signs 32 0xb562b281b198b597b19752b681939783b273827352739173217387a1b7819871957187419731849032709840b398b198b597b297b184917481939783b18391738173807387a184a1b781957187419031803192a084909840b398b794b184a9749174b193819397839173807387a18471537197319031984091748193a9839783a2739173a07387a175a184a1a471a371))).map Grid.toRows)
private def box27686_23_gram1190_run0 : Option (Grid 12) := box27686_23_gram1190_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1190_run0_eq : (box27686_23_gram1189_left.bind (run row27686Orientation.signs 32 0xb562b281b198b597b19752b681939783b273827352739173217387a1b7819871957187419731849032709840b398b198b597b297b184917481939783b18391738173807387a184a1b781957187419031803192a084909840b398b794b184a9749174b193819397839173807387a18471537197319031984091748193a9839783a2739173a07387a175a184a1a471a371)) = box27686_23_gram1190_run0 := by decide +kernel

private def box27686_23_gram1190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1190_run0.bind (run row27686Orientation.signs 32 0xb562b281b198b597b19752b681939783b273827352739173217387a1b7819871957187419731849032709840b398b198b597b297b184917481939783b18391738173807387a184a1b781957187419031))).map Grid.toRows)
private def box27686_23_gram1190_run32 : Option (Grid 12) := box27686_23_gram1190_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1190_run32_eq : (box27686_23_gram1190_run0.bind (run row27686Orientation.signs 32 0xb562b281b198b597b19752b681939783b273827352739173217387a1b7819871957187419731849032709840b398b198b597b297b184917481939783b18391738173807387a184a1b781957187419031)) = box27686_23_gram1190_run32 := by decide +kernel

private def box27686_23_gram1190_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1190_run32.bind (run row27686Orientation.signs 8 0xb562b281b198b597b19752b681939783))).map Grid.toRows)
private def box27686_23_gram1190_run64 : Option (Grid 12) := box27686_23_gram1190_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1190_run64_eq : (box27686_23_gram1190_run32.bind (run row27686Orientation.signs 8 0xb562b281b198b597b19752b681939783)) = box27686_23_gram1190_run64 := by decide +kernel

private theorem box27686_23_gram1190_run : box27686_23_gram1189_left.bind (run row27686Orientation.signs 72 0xb562b281b198b597b19752b681939783b273827352739173217387a1b7819871957187419731849032709840b398b198b597b297b184917481939783b18391738173807387a184a1b781957187419031803192a084909840b398b794b184a9749174b193819397839173807387a18471537197319031984091748193a9839783a2739173a07387a175a184a1a471a371) = box27686_23_gram1190_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xb562b281b198b597b19752b681939783b273827352739173217387a1b7819871957187419731849032709840b398b198b597b297b184917481939783b18391738173807387a184a1b781957187419031803192a084909840b398b794b184a9749174b193819397839173807387a18471537197319031984091748193a9839783a2739173a07387a175a184a1a471a371 box27686_23_gram1190_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xb562b281b198b597b19752b681939783b273827352739173217387a1b7819871957187419731849032709840b398b198b597b297b184917481939783b18391738173807387a184a1b781957187419031 box27686_23_gram1190_run32_eq (box27686_23_gram1190_run64_eq))

def box27686_23_gram1190 : Tree 12 := .close 72 0xb562b281b198b597b19752b681939783b273827352739173217387a1b7819871957187419731849032709840b398b198b597b297b184917481939783b18391738173807387a184a1b781957187419031803192a084909840b398b794b184a9749174b193819397839173807387a18471537197319031984091748193a9839783a2739173a07387a175a184a1a471a371
private theorem box27686_23_gram1190_checked : box27686_23_gram1190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1189_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1190_run (by decide +kernel)

private def box27686_23_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1189_right.bind (run row27686Orientation.signs 32 0x9174819397839173807387a1917481939783917387a1b18491748193978391737653637287a1917481939783917387a18471917481939783b183917387a19031b3989174b79381939783917387a19840b398917481939783917387a1847198409174819397839173807387a1917481939783917387a170515031917481939783917387a153419840917481939783917387a1847154719174819397839173507387a175a1))).map Grid.toRows)
private def box27686_23_gram1191_run0 : Option (Grid 12) := box27686_23_gram1191_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1191_run0_eq : (box27686_23_gram1189_right.bind (run row27686Orientation.signs 32 0x9174819397839173807387a1917481939783917387a1b18491748193978391737653637287a1917481939783917387a18471917481939783b183917387a19031b3989174b79381939783917387a19840b398917481939783917387a1847198409174819397839173807387a1917481939783917387a170515031917481939783917387a153419840917481939783917387a1847154719174819397839173507387a175a1)) = box27686_23_gram1191_run0 := by decide +kernel

private def box27686_23_gram1191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1191_run0.bind (run row27686Orientation.signs 32 0x9174819397839173807387a1917481939783917387a1b18491748193978391737653637287a1917481939783917387a18471917481939783b183917387a19031b3989174b79381939783917387a19840b398917481939783917387a18471984091748193))).map Grid.toRows)
private def box27686_23_gram1191_run32 : Option (Grid 12) := box27686_23_gram1191_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1191_run32_eq : (box27686_23_gram1191_run0.bind (run row27686Orientation.signs 32 0x9174819397839173807387a1917481939783917387a1b18491748193978391737653637287a1917481939783917387a18471917481939783b183917387a19031b3989174b79381939783917387a19840b398917481939783917387a18471984091748193)) = box27686_23_gram1191_run32 := by decide +kernel

private def box27686_23_gram1191_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1191_run32.bind (run row27686Orientation.signs 18 0x9174819397839173807387a1917481939783917387a1b184917481939783917376536372))).map Grid.toRows)
private def box27686_23_gram1191_run64 : Option (Grid 12) := box27686_23_gram1191_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1191_run64_eq : (box27686_23_gram1191_run32.bind (run row27686Orientation.signs 18 0x9174819397839173807387a1917481939783917387a1b184917481939783917376536372)) = box27686_23_gram1191_run64 := by decide +kernel

private theorem box27686_23_gram1191_run : box27686_23_gram1189_right.bind (run row27686Orientation.signs 82 0x9174819397839173807387a1917481939783917387a1b18491748193978391737653637287a1917481939783917387a18471917481939783b183917387a19031b3989174b79381939783917387a19840b398917481939783917387a1847198409174819397839173807387a1917481939783917387a170515031917481939783917387a153419840917481939783917387a1847154719174819397839173507387a175a1) = box27686_23_gram1191_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x9174819397839173807387a1917481939783917387a1b18491748193978391737653637287a1917481939783917387a18471917481939783b183917387a19031b3989174b79381939783917387a19840b398917481939783917387a1847198409174819397839173807387a1917481939783917387a170515031917481939783917387a153419840917481939783917387a1847154719174819397839173507387a175a1 box27686_23_gram1191_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x9174819397839173807387a1917481939783917387a1b18491748193978391737653637287a1917481939783917387a18471917481939783b183917387a19031b3989174b79381939783917387a19840b398917481939783917387a18471984091748193 box27686_23_gram1191_run32_eq (box27686_23_gram1191_run64_eq))

private def box27686_23_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1191_run64 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1191_left : Option (Grid 12) := box27686_23_gram1191_leftRows.map Grid.ofRows
private theorem box27686_23_gram1191_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1191_run64 0 0 3 7 (72105086089915) false = box27686_23_gram1191_left := by decide +kernel

private def box27686_23_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1191_run64 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1191_right : Option (Grid 12) := box27686_23_gram1191_rightRows.map Grid.ofRows
private theorem box27686_23_gram1191_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1191_run64 0 0 3 7 (72105086089915) true = box27686_23_gram1191_right := by decide +kernel

private def box27686_23_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1191_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a1967195718471874197319031862176218490984096b861a591748193978386738273917321738073a6537692635287a19031403192a03270a9409840917484938193a9839783a27352739173a073637287a18471a371537143719731903170313270))).map Grid.toRows)
private def box27686_23_gram1192_run0 : Option (Grid 12) := box27686_23_gram1192_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1192_run0_eq : (box27686_23_gram1191_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a1967195718471874197319031862176218490984096b861a591748193978386738273917321738073a6537692635287a19031403192a03270a9409840917484938193a9839783a27352739173a073637287a18471a371537143719731903170313270)) = box27686_23_gram1192_run0 := by decide +kernel

private def box27686_23_gram1192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1192_run0.bind (run row27686Orientation.signs 23 0x409898b696759783807387a1967195718471874197319031862176218490984096b861a591748193978386738273))).map Grid.toRows)
private def box27686_23_gram1192_run32 : Option (Grid 12) := box27686_23_gram1192_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1192_run32_eq : (box27686_23_gram1192_run0.bind (run row27686Orientation.signs 23 0x409898b696759783807387a1967195718471874197319031862176218490984096b861a591748193978386738273)) = box27686_23_gram1192_run32 := by decide +kernel

private theorem box27686_23_gram1192_run : box27686_23_gram1191_left.bind (run row27686Orientation.signs 55 0x409898b696759783807387a1967195718471874197319031862176218490984096b861a591748193978386738273917321738073a6537692635287a19031403192a03270a9409840917484938193a9839783a27352739173a073637287a18471a371537143719731903170313270) = box27686_23_gram1192_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x409898b696759783807387a1967195718471874197319031862176218490984096b861a591748193978386738273917321738073a6537692635287a19031403192a03270a9409840917484938193a9839783a27352739173a073637287a18471a371537143719731903170313270 box27686_23_gram1192_run0_eq (box27686_23_gram1192_run32_eq)

def box27686_23_gram1192 : Tree 12 := .close 55 0x409898b696759783807387a1967195718471874197319031862176218490984096b861a591748193978386738273917321738073a6537692635287a19031403192a03270a9409840917484938193a9839783a27352739173a073637287a18471a371537143719731903170313270
private theorem box27686_23_gram1192_checked : box27686_23_gram1192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1191_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1192_run (by decide +kernel)

private def box27686_23_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1191_right.bind (run row27686Orientation.signs 32 0xb265b273b753b792b562b28192a0b398b198b597b297b26581939783a273827352739173217387a1b781957197318731903192a03270a9409840b198b597b184917484938193a9839783a2739173a073807387a1b78195718471a371537143719731903170319840))).map Grid.toRows)
private def box27686_23_gram1193_run0 : Option (Grid 12) := box27686_23_gram1193_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1193_run0_eq : (box27686_23_gram1191_right.bind (run row27686Orientation.signs 32 0xb265b273b753b792b562b28192a0b398b198b597b297b26581939783a273827352739173217387a1b781957197318731903192a03270a9409840b198b597b184917484938193a9839783a2739173a073807387a1b78195718471a371537143719731903170319840)) = box27686_23_gram1193_run0 := by decide +kernel

private def box27686_23_gram1193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1193_run0.bind (run row27686Orientation.signs 20 0xb265b273b753b792b562b28192a0b398b198b597b297b26581939783a273827352739173217387a1))).map Grid.toRows)
private def box27686_23_gram1193_run32 : Option (Grid 12) := box27686_23_gram1193_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1193_run32_eq : (box27686_23_gram1193_run0.bind (run row27686Orientation.signs 20 0xb265b273b753b792b562b28192a0b398b198b597b297b26581939783a273827352739173217387a1)) = box27686_23_gram1193_run32 := by decide +kernel

private theorem box27686_23_gram1193_run : box27686_23_gram1191_right.bind (run row27686Orientation.signs 52 0xb265b273b753b792b562b28192a0b398b198b597b297b26581939783a273827352739173217387a1b781957197318731903192a03270a9409840b198b597b184917484938193a9839783a2739173a073807387a1b78195718471a371537143719731903170319840) = box27686_23_gram1193_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb265b273b753b792b562b28192a0b398b198b597b297b26581939783a273827352739173217387a1b781957197318731903192a03270a9409840b198b597b184917484938193a9839783a2739173a073807387a1b78195718471a371537143719731903170319840 box27686_23_gram1193_run0_eq (box27686_23_gram1193_run32_eq)

def box27686_23_gram1193 : Tree 12 := .close 52 0xb265b273b753b792b562b28192a0b398b198b597b297b26581939783a273827352739173217387a1b781957197318731903192a03270a9409840b198b597b184917484938193a9839783a2739173a073807387a1b78195718471a371537143719731903170319840
private theorem box27686_23_gram1193_checked : box27686_23_gram1193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1191_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1193_run (by decide +kernel)

def box27686_23_gram1191 : Tree 12 := .split 82 0x9174819397839173807387a1917481939783917387a1b18491748193978391737653637287a1917481939783917387a18471917481939783b183917387a19031b3989174b79381939783917387a19840b398917481939783917387a1847198409174819397839173807387a1917481939783917387a170515031917481939783917387a153419840917481939783917387a1847154719174819397839173507387a175a1 3 7 (72105086089915) box27686_23_gram1192 box27686_23_gram1193
private theorem box27686_23_gram1191_checked : box27686_23_gram1191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1189_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1191_run box27686_23_gram1191_left_eq box27686_23_gram1191_right_eq box27686_23_gram1192_checked box27686_23_gram1193_checked

def box27686_23_gram1189 : Tree 12 := .split 41 0x9174978387a181939173984091749783807387a1819391739174978387a18193984084a0807387a1849381939840849384a080734031984084a787a380a3a0739143a07287a1a4718471a371637143717031 1 10 (105745263104631) box27686_23_gram1190 box27686_23_gram1191
private theorem box27686_23_gram1189_checked : box27686_23_gram1189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1187_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1189_run box27686_23_gram1189_left_eq box27686_23_gram1189_right_eq box27686_23_gram1190_checked box27686_23_gram1191_checked

def box27686_23_gram1187 : Tree 12 := .split 5 0x9230327043a7a3717031 1 7 (-60200440474821) box27686_23_gram1188 box27686_23_gram1189
private theorem box27686_23_gram1187_checked : box27686_23_gram1187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1186_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1187_run box27686_23_gram1187_left_eq box27686_23_gram1187_right_eq box27686_23_gram1188_checked box27686_23_gram1189_checked

private def box27686_23_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1186_right.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031))).map Grid.toRows)
private def box27686_23_gram1194_run0 : Option (Grid 12) := box27686_23_gram1194_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1194_run0_eq : (box27686_23_gram1186_right.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031)) = box27686_23_gram1194_run0 := by decide +kernel

private theorem box27686_23_gram1194_run : box27686_23_gram1186_right.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031) = box27686_23_gram1194_run0 :=
  box27686_23_gram1194_run0_eq

private def box27686_23_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1194_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram1194_left : Option (Grid 12) := box27686_23_gram1194_leftRows.map Grid.ofRows
private theorem box27686_23_gram1194_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1194_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram1194_left := by decide +kernel

private def box27686_23_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1194_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram1194_right : Option (Grid 12) := box27686_23_gram1194_rightRows.map Grid.ofRows
private theorem box27686_23_gram1194_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1194_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram1194_right := by decide +kernel

private def box27686_23_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1194_left.bind (run row27686Orientation.signs 32 0x40314310409884a743a7a487a3879873807387a18731903180318490984081939173847197319031984091749783807387a1819384a0984084308493807387a198719741403187a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_23_gram1195_run0 : Option (Grid 12) := box27686_23_gram1195_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1195_run0_eq : (box27686_23_gram1194_left.bind (run row27686Orientation.signs 32 0x40314310409884a743a7a487a3879873807387a18731903180318490984081939173847197319031984091749783807387a1819384a0984084308493807387a198719741403187a3a0739143a471a37143717031)) = box27686_23_gram1195_run0 := by decide +kernel

private def box27686_23_gram1195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1195_run0.bind (run row27686Orientation.signs 10 0x40314310409884a743a7a487a3879873807387a1))).map Grid.toRows)
private def box27686_23_gram1195_run32 : Option (Grid 12) := box27686_23_gram1195_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1195_run32_eq : (box27686_23_gram1195_run0.bind (run row27686Orientation.signs 10 0x40314310409884a743a7a487a3879873807387a1)) = box27686_23_gram1195_run32 := by decide +kernel

private theorem box27686_23_gram1195_run : box27686_23_gram1194_left.bind (run row27686Orientation.signs 42 0x40314310409884a743a7a487a3879873807387a18731903180318490984081939173847197319031984091749783807387a1819384a0984084308493807387a198719741403187a3a0739143a471a37143717031) = box27686_23_gram1195_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x40314310409884a743a7a487a3879873807387a18731903180318490984081939173847197319031984091749783807387a1819384a0984084308493807387a198719741403187a3a0739143a471a37143717031 box27686_23_gram1195_run0_eq (box27686_23_gram1195_run32_eq)

def box27686_23_gram1195 : Tree 12 := .close 42 0x40314310409884a743a7a487a3879873807387a18731903180318490984081939173847197319031984091749783807387a1819384a0984084308493807387a198719741403187a3a0739143a471a37143717031
private theorem box27686_23_gram1195_checked : box27686_23_gram1195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1194_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1195_run (by decide +kernel)

private def box27686_23_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1194_right.bind (run row27686Orientation.signs 32 0xb3989174978387a19840819391739174978387a18471819391739174978387a1819391739174978387a1984081939174978387a18493819398a084a0a9408493a9832173807387a1987197314031327087a3a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_23_gram1196_run0 : Option (Grid 12) := box27686_23_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1196_run0_eq : (box27686_23_gram1194_right.bind (run row27686Orientation.signs 32 0xb3989174978387a19840819391739174978387a18471819391739174978387a1819391739174978387a1984081939174978387a18493819398a084a0a9408493a9832173807387a1987197314031327087a3a0739143a072a471a37143717031)) = box27686_23_gram1196_run0 := by decide +kernel

private def box27686_23_gram1196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1196_run0.bind (run row27686Orientation.signs 16 0xb3989174978387a19840819391739174978387a18471819391739174978387a1))).map Grid.toRows)
private def box27686_23_gram1196_run32 : Option (Grid 12) := box27686_23_gram1196_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1196_run32_eq : (box27686_23_gram1196_run0.bind (run row27686Orientation.signs 16 0xb3989174978387a19840819391739174978387a18471819391739174978387a1)) = box27686_23_gram1196_run32 := by decide +kernel

private theorem box27686_23_gram1196_run : box27686_23_gram1194_right.bind (run row27686Orientation.signs 48 0xb3989174978387a19840819391739174978387a18471819391739174978387a1819391739174978387a1984081939174978387a18493819398a084a0a9408493a9832173807387a1987197314031327087a3a0739143a072a471a37143717031) = box27686_23_gram1196_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb3989174978387a19840819391739174978387a18471819391739174978387a1819391739174978387a1984081939174978387a18493819398a084a0a9408493a9832173807387a1987197314031327087a3a0739143a072a471a37143717031 box27686_23_gram1196_run0_eq (box27686_23_gram1196_run32_eq)

private def box27686_23_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1196_run32 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram1196_left : Option (Grid 12) := box27686_23_gram1196_leftRows.map Grid.ofRows
private theorem box27686_23_gram1196_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1196_run32 0 0 1 10 (105745263104631) false = box27686_23_gram1196_left := by decide +kernel

private def box27686_23_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1196_run32 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram1196_right : Option (Grid 12) := box27686_23_gram1196_rightRows.map Grid.ofRows
private theorem box27686_23_gram1196_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1196_run32 0 0 1 10 (105745263104631) true = box27686_23_gram1196_right := by decide +kernel

private def box27686_23_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1196_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b28182718731b198b597b297b19791748193978382735273917387a1b781957153718741973192a08490a9409840b1849174b7938193a9839783b183a27391738173807387a175a1a0818471a3719031))).map Grid.toRows)
private def box27686_23_gram1197_run0 : Option (Grid 12) := box27686_23_gram1197_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1197_run0_eq : (box27686_23_gram1196_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b28182718731b198b597b297b19791748193978382735273917387a1b781957153718741973192a08490a9409840b1849174b7938193a9839783b183a27391738173807387a175a1a0818471a3719031)) = box27686_23_gram1197_run0 := by decide +kernel

private def box27686_23_gram1197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1197_run0.bind (run row27686Orientation.signs 11 0x52b6b265b562b28182718731b198b597b297b1979174))).map Grid.toRows)
private def box27686_23_gram1197_run32 : Option (Grid 12) := box27686_23_gram1197_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1197_run32_eq : (box27686_23_gram1197_run0.bind (run row27686Orientation.signs 11 0x52b6b265b562b28182718731b198b597b297b1979174)) = box27686_23_gram1197_run32 := by decide +kernel

private theorem box27686_23_gram1197_run : box27686_23_gram1196_left.bind (run row27686Orientation.signs 43 0x52b6b265b562b28182718731b198b597b297b19791748193978382735273917387a1b781957153718741973192a08490a9409840b1849174b7938193a9839783b183a27391738173807387a175a1a0818471a3719031) = box27686_23_gram1197_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b265b562b28182718731b198b597b297b19791748193978382735273917387a1b781957153718741973192a08490a9409840b1849174b7938193a9839783b183a27391738173807387a175a1a0818471a3719031 box27686_23_gram1197_run0_eq (box27686_23_gram1197_run32_eq)

def box27686_23_gram1197 : Tree 12 := .close 43 0x52b6b265b562b28182718731b198b597b297b19791748193978382735273917387a1b781957153718741973192a08490a9409840b1849174b7938193a9839783b183a27391738173807387a175a1a0818471a3719031
private theorem box27686_23_gram1197_checked : box27686_23_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1196_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1197_run (by decide +kernel)

private def box27686_23_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1196_right.bind (run row27686Orientation.signs 32 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6b265b1849174819397839173807387a1b781a08140819571847197318731903192a084909840b198b597b29752b6b1849174819397839173807387a1b78140819571847197318731903192a08490a9809840b198b597b297b1849174819397839173807387a1b781a08140819571847197318731903192a08490a980a9409840b198b1849174819397839173807387a1a081408184719031849098409174819397839173807387a184719031917481939783917387a1917481939783a2739173217387a13270917481939783b1839173a07387a170515031b3989174b7938193978352739173507387a1537198409174819397839173807387a175a18471a371))).map Grid.toRows)
private def box27686_23_gram1198_run0 : Option (Grid 12) := box27686_23_gram1198_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1198_run0_eq : (box27686_23_gram1196_right.bind (run row27686Orientation.signs 32 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6b265b1849174819397839173807387a1b781a08140819571847197318731903192a084909840b198b597b29752b6b1849174819397839173807387a1b78140819571847197318731903192a08490a9809840b198b597b297b1849174819397839173807387a1b781a08140819571847197318731903192a08490a980a9409840b198b1849174819397839173807387a1a081408184719031849098409174819397839173807387a184719031917481939783917387a1917481939783a2739173217387a13270917481939783b1839173a07387a170515031b3989174b7938193978352739173507387a1537198409174819397839173807387a175a18471a371)) = box27686_23_gram1198_run0 := by decide +kernel

private def box27686_23_gram1198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1198_run0.bind (run row27686Orientation.signs 32 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6b265b1849174819397839173807387a1b781a08140819571847197318731903192a084909840b198b597b29752b6b1849174819397839173807387a1b78140819571847197318731903192a08490a9809840b198b597b297b1849174819397839173807387a1b781a08140819571847197318731903192a08490a980a9409840b198b1849174819397839173807387a1a081408184719031849098409174819397839173807387a184719031917481939783917387a1917481939783a2739173))).map Grid.toRows)
private def box27686_23_gram1198_run32 : Option (Grid 12) := box27686_23_gram1198_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1198_run32_eq : (box27686_23_gram1198_run0.bind (run row27686Orientation.signs 32 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6b265b1849174819397839173807387a1b781a08140819571847197318731903192a084909840b198b597b29752b6b1849174819397839173807387a1b78140819571847197318731903192a08490a9809840b198b597b297b1849174819397839173807387a1b781a08140819571847197318731903192a08490a980a9409840b198b1849174819397839173807387a1a081408184719031849098409174819397839173807387a184719031917481939783917387a1917481939783a2739173)) = box27686_23_gram1198_run32 := by decide +kernel

private def box27686_23_gram1198_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1198_run32.bind (run row27686Orientation.signs 32 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6b265b1849174819397839173807387a1b781a08140819571847197318731903192a084909840b198b597b29752b6b1849174819397839173807387a1b78140819571847197318731903192a08490a9809840b198b597b297b1849174819397839173807387a1b781a08140819571847197318731903192a08490a980a9409840))).map Grid.toRows)
private def box27686_23_gram1198_run64 : Option (Grid 12) := box27686_23_gram1198_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1198_run64_eq : (box27686_23_gram1198_run32.bind (run row27686Orientation.signs 32 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6b265b1849174819397839173807387a1b781a08140819571847197318731903192a084909840b198b597b29752b6b1849174819397839173807387a1b78140819571847197318731903192a08490a9809840b198b597b297b1849174819397839173807387a1b781a08140819571847197318731903192a08490a980a9409840)) = box27686_23_gram1198_run64 := by decide +kernel

private def box27686_23_gram1198_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1198_run64.bind (run row27686Orientation.signs 32 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6b265b1849174819397839173807387a1b781a08140819571847197318731903192a084909840b198b597b29752b6b1849174819397839173807387a1b7814081))).map Grid.toRows)
private def box27686_23_gram1198_run96 : Option (Grid 12) := box27686_23_gram1198_run96Rows.map Grid.ofRows
private theorem box27686_23_gram1198_run96_eq : (box27686_23_gram1198_run64.bind (run row27686Orientation.signs 32 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6b265b1849174819397839173807387a1b781a08140819571847197318731903192a084909840b198b597b29752b6b1849174819397839173807387a1b7814081)) = box27686_23_gram1198_run96 := by decide +kernel

private def box27686_23_gram1198_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1198_run96.bind (run row27686Orientation.signs 31 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6))).map Grid.toRows)
private def box27686_23_gram1198_run128 : Option (Grid 12) := box27686_23_gram1198_run128Rows.map Grid.ofRows
private theorem box27686_23_gram1198_run128_eq : (box27686_23_gram1198_run96.bind (run row27686Orientation.signs 31 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6)) = box27686_23_gram1198_run128 := by decide +kernel

private theorem box27686_23_gram1198_run : box27686_23_gram1196_right.bind (run row27686Orientation.signs 159 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6b265b1849174819397839173807387a1b781a08140819571847197318731903192a084909840b198b597b29752b6b1849174819397839173807387a1b78140819571847197318731903192a08490a9809840b198b597b297b1849174819397839173807387a1b781a08140819571847197318731903192a08490a980a9409840b198b1849174819397839173807387a1a081408184719031849098409174819397839173807387a184719031917481939783917387a1917481939783a2739173217387a13270917481939783b1839173a07387a170515031b3989174b7938193978352739173507387a1537198409174819397839173807387a175a18471a371) = box27686_23_gram1198_run128 :=
  run_from_eq row27686Orientation.signs 32 127 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6b265b1849174819397839173807387a1b781a08140819571847197318731903192a084909840b198b597b29752b6b1849174819397839173807387a1b78140819571847197318731903192a08490a9809840b198b597b297b1849174819397839173807387a1b781a08140819571847197318731903192a08490a980a9409840b198b1849174819397839173807387a1a081408184719031849098409174819397839173807387a184719031917481939783917387a1917481939783a2739173217387a13270917481939783b1839173a07387a170515031b3989174b7938193978352739173507387a1537198409174819397839173807387a175a18471a371 box27686_23_gram1198_run0_eq (run_from_eq row27686Orientation.signs 32 95 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6b265b1849174819397839173807387a1b781a08140819571847197318731903192a084909840b198b597b29752b6b1849174819397839173807387a1b78140819571847197318731903192a08490a9809840b198b597b297b1849174819397839173807387a1b781a08140819571847197318731903192a08490a980a9409840b198b1849174819397839173807387a1a081408184719031849098409174819397839173807387a184719031917481939783917387a1917481939783a2739173 box27686_23_gram1198_run32_eq (run_from_eq row27686Orientation.signs 32 63 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6b265b1849174819397839173807387a1b781a08140819571847197318731903192a084909840b198b597b29752b6b1849174819397839173807387a1b78140819571847197318731903192a08490a9809840b198b597b297b1849174819397839173807387a1b781a08140819571847197318731903192a08490a980a9409840 box27686_23_gram1198_run64_eq (run_from_eq row27686Orientation.signs 32 31 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6b265b1849174819397839173807387a1b781a08140819571847197318731903192a084909840b198b597b29752b6b1849174819397839173807387a1b7814081 box27686_23_gram1198_run96_eq (box27686_23_gram1198_run128_eq))))

def box27686_23_gram1198 : Tree 12 := .close 159 0x52b3b253b562b28182b992b8b398b198b597b19752b6b265917481939783b27382739173b79287a1b78195719731873192a0a9809840b398b597b29752b6b265b1849174819397839173807387a1b781a08140819571847197318731903192a084909840b198b597b29752b6b1849174819397839173807387a1b78140819571847197318731903192a08490a9809840b198b597b297b1849174819397839173807387a1b781a08140819571847197318731903192a08490a980a9409840b198b1849174819397839173807387a1a081408184719031849098409174819397839173807387a184719031917481939783917387a1917481939783a2739173217387a13270917481939783b1839173a07387a170515031b3989174b7938193978352739173507387a1537198409174819397839173807387a175a18471a371
private theorem box27686_23_gram1198_checked : box27686_23_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1196_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1198_run (by decide +kernel)

def box27686_23_gram1196 : Tree 12 := .split 48 0xb3989174978387a19840819391739174978387a18471819391739174978387a1819391739174978387a1984081939174978387a18493819398a084a0a9408493a9832173807387a1987197314031327087a3a0739143a072a471a37143717031 1 10 (105745263104631) box27686_23_gram1197 box27686_23_gram1198
private theorem box27686_23_gram1196_checked : box27686_23_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1194_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1196_run box27686_23_gram1196_left_eq box27686_23_gram1196_right_eq box27686_23_gram1197_checked box27686_23_gram1198_checked

def box27686_23_gram1194 : Tree 12 := .split 5 0x9230327043a7a3717031 1 7 (-60200440474821) box27686_23_gram1195 box27686_23_gram1196
private theorem box27686_23_gram1194_checked : box27686_23_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1186_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1194_run box27686_23_gram1194_left_eq box27686_23_gram1194_right_eq box27686_23_gram1195_checked box27686_23_gram1196_checked

def box27686_23_gram1186 : Tree 12 := .split 1 0xa471 3 7 (78023174260863) box27686_23_gram1187 box27686_23_gram1194
private theorem box27686_23_gram1186_checked : box27686_23_gram1186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1182_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1186_run box27686_23_gram1186_left_eq box27686_23_gram1186_right_eq box27686_23_gram1187_checked box27686_23_gram1194_checked

def box27686_23_gram1182 : Tree 12 := .split 0 0x0 1 10 (94359057447178) box27686_23_gram1183 box27686_23_gram1186
theorem box27686_23_gram1182_checked : box27686_23_gram1182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1181_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1182_run box27686_23_gram1182_left_eq box27686_23_gram1182_right_eq box27686_23_gram1183_checked box27686_23_gram1186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
