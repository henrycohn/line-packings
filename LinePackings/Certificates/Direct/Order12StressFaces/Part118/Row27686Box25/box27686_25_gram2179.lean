module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram2179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2178_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_25_gram2179_run0 : Option (Grid 12) := box27686_25_gram2179_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2179_run0_eq : (box27686_25_gram2178_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_25_gram2179_run0 := by decide +kernel

private theorem box27686_25_gram2179_run : box27686_25_gram2178_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_25_gram2179_run0 :=
  box27686_25_gram2179_run0_eq

private def box27686_25_gram2179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2179_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram2179_left : Option (Grid 12) := box27686_25_gram2179_leftRows.map Grid.ofRows
private theorem box27686_25_gram2179_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2179_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram2179_left := by decide +kernel

private def box27686_25_gram2179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2179_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram2179_right : Option (Grid 12) := box27686_25_gram2179_rightRows.map Grid.ofRows
private theorem box27686_25_gram2179_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2179_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram2179_right := by decide +kernel

private def box27686_25_gram2180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2179_left.bind (run row27686Orientation.signs 4 0x63723270a0727031))).map Grid.toRows)
private def box27686_25_gram2180_run0 : Option (Grid 12) := box27686_25_gram2180_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2180_run0_eq : (box27686_25_gram2179_left.bind (run row27686Orientation.signs 4 0x63723270a0727031)) = box27686_25_gram2180_run0 := by decide +kernel

private theorem box27686_25_gram2180_run : box27686_25_gram2179_left.bind (run row27686Orientation.signs 4 0x63723270a0727031) = box27686_25_gram2180_run0 :=
  box27686_25_gram2180_run0_eq

private def box27686_25_gram2180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2180_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2180_left : Option (Grid 12) := box27686_25_gram2180_leftRows.map Grid.ofRows
private theorem box27686_25_gram2180_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2180_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2180_left := by decide +kernel

private def box27686_25_gram2180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2180_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2180_right : Option (Grid 12) := box27686_25_gram2180_rightRows.map Grid.ofRows
private theorem box27686_25_gram2180_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2180_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2180_right := by decide +kernel

private def box27686_25_gram2181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2180_left.bind (run row27686Orientation.signs 8 0x637276535471403187a375a1a471a371))).map Grid.toRows)
private def box27686_25_gram2181_run0 : Option (Grid 12) := box27686_25_gram2181_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2181_run0_eq : (box27686_25_gram2180_left.bind (run row27686Orientation.signs 8 0x637276535471403187a375a1a471a371)) = box27686_25_gram2181_run0 := by decide +kernel

private theorem box27686_25_gram2181_run : box27686_25_gram2180_left.bind (run row27686Orientation.signs 8 0x637276535471403187a375a1a471a371) = box27686_25_gram2181_run0 :=
  box27686_25_gram2181_run0_eq

private def box27686_25_gram2181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2181_run0 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram2181_left : Option (Grid 12) := box27686_25_gram2181_leftRows.map Grid.ofRows
private theorem box27686_25_gram2181_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2181_run0 0 0 3 7 (72814261636184) false = box27686_25_gram2181_left := by decide +kernel

private def box27686_25_gram2181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2181_run0 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram2181_right : Option (Grid 12) := box27686_25_gram2181_rightRows.map Grid.ofRows
private theorem box27686_25_gram2181_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2181_run0 0 0 3 7 (72814261636184) true = box27686_25_gram2181_right := by decide +kernel

private def box27686_25_gram2182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2181_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175819396718621762198406175807387a19731762184a061a584938273817321738073a65376539143904363524031327043a787a35273a073a072a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram2182_run0 : Option (Grid 12) := box27686_25_gram2182_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2182_run0_eq : (box27686_25_gram2181_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175819396718621762198406175807387a19731762184a061a584938273817321738073a65376539143904363524031327043a787a35273a073a072a3715371437170313270)) = box27686_25_gram2182_run0 := by decide +kernel

private def box27686_25_gram2182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2182_run0.bind (run row27686Orientation.signs 9 0x70627681608186b996b898b6617581939671))).map Grid.toRows)
private def box27686_25_gram2182_run32 : Option (Grid 12) := box27686_25_gram2182_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2182_run32_eq : (box27686_25_gram2182_run0.bind (run row27686Orientation.signs 9 0x70627681608186b996b898b6617581939671)) = box27686_25_gram2182_run32 := by decide +kernel

private theorem box27686_25_gram2182_run : box27686_25_gram2181_left.bind (run row27686Orientation.signs 41 0x70627681608186b996b898b66175819396718621762198406175807387a19731762184a061a584938273817321738073a65376539143904363524031327043a787a35273a073a072a3715371437170313270) = box27686_25_gram2182_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x70627681608186b996b898b66175819396718621762198406175807387a19731762184a061a584938273817321738073a65376539143904363524031327043a787a35273a073a072a3715371437170313270 box27686_25_gram2182_run0_eq (box27686_25_gram2182_run32_eq)

def box27686_25_gram2182 : Tree 12 := .close 41 0x70627681608186b996b898b66175819396718621762198406175807387a19731762184a061a584938273817321738073a65376539143904363524031327043a787a35273a073a072a3715371437170313270
private theorem box27686_25_gram2182_checked : box27686_25_gram2182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2181_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2182_run (by decide +kernel)

private def box27686_25_gram2183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2181_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661759671862176219840617581938273975387a195419731762184a0984061a5817321738073a65376539143635287a1403184a0327084a743a787a35273a0738073a072a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram2183_run0 : Option (Grid 12) := box27686_25_gram2183_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2183_run0_eq : (box27686_25_gram2181_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661759671862176219840617581938273975387a195419731762184a0984061a5817321738073a65376539143635287a1403184a0327084a743a787a35273a0738073a072a3715371437170313270)) = box27686_25_gram2183_run0 := by decide +kernel

private def box27686_25_gram2183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2183_run0.bind (run row27686Orientation.signs 13 0x81628132826186b996b898b66175967186217621984061758193))).map Grid.toRows)
private def box27686_25_gram2183_run32 : Option (Grid 12) := box27686_25_gram2183_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2183_run32_eq : (box27686_25_gram2183_run0.bind (run row27686Orientation.signs 13 0x81628132826186b996b898b66175967186217621984061758193)) = box27686_25_gram2183_run32 := by decide +kernel

private theorem box27686_25_gram2183_run : box27686_25_gram2181_right.bind (run row27686Orientation.signs 45 0x81628132826186b996b898b661759671862176219840617581938273975387a195419731762184a0984061a5817321738073a65376539143635287a1403184a0327084a743a787a35273a0738073a072a3715371437170313270) = box27686_25_gram2183_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x81628132826186b996b898b661759671862176219840617581938273975387a195419731762184a0984061a5817321738073a65376539143635287a1403184a0327084a743a787a35273a0738073a072a3715371437170313270 box27686_25_gram2183_run0_eq (box27686_25_gram2183_run32_eq)

def box27686_25_gram2183 : Tree 12 := .close 45 0x81628132826186b996b898b661759671862176219840617581938273975387a195419731762184a0984061a5817321738073a65376539143635287a1403184a0327084a743a787a35273a0738073a072a3715371437170313270
private theorem box27686_25_gram2183_checked : box27686_25_gram2183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2181_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2183_run (by decide +kernel)

def box27686_25_gram2181 : Tree 12 := .split 8 0x637276535471403187a375a1a471a371 3 7 (72814261636184) box27686_25_gram2182 box27686_25_gram2183
private theorem box27686_25_gram2181_checked : box27686_25_gram2181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2180_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2181_run box27686_25_gram2181_left_eq box27686_25_gram2181_right_eq box27686_25_gram2182_checked box27686_25_gram2183_checked

private def box27686_25_gram2184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2180_right.bind (run row27686Orientation.signs 17 0x32a0a273527332a0a0515031a2735471537132a0a273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram2184_run0 : Option (Grid 12) := box27686_25_gram2184_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2184_run0_eq : (box27686_25_gram2180_right.bind (run row27686Orientation.signs 17 0x32a0a273527332a0a0515031a2735471537132a0a273a073507387a175a1a471a371)) = box27686_25_gram2184_run0 := by decide +kernel

private theorem box27686_25_gram2184_run : box27686_25_gram2180_right.bind (run row27686Orientation.signs 17 0x32a0a273527332a0a0515031a2735471537132a0a273a073507387a175a1a471a371) = box27686_25_gram2184_run0 :=
  box27686_25_gram2184_run0_eq

private def box27686_25_gram2184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2184_run0 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram2184_left : Option (Grid 12) := box27686_25_gram2184_leftRows.map Grid.ofRows
private theorem box27686_25_gram2184_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2184_run0 0 0 3 7 (72814261636184) false = box27686_25_gram2184_left := by decide +kernel

private def box27686_25_gram2184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2184_run0 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram2184_right : Option (Grid 12) := box27686_25_gram2184_rightRows.map Grid.ofRows
private theorem box27686_25_gram2184_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2184_run0 0 0 3 7 (72814261636184) true = box27686_25_gram2184_right := by decide +kernel

private def box27686_25_gram2185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2184_left.bind (run row27686Orientation.signs 32 0x76326371763163b996b8b39898b6967186b996b898b6617596718621762198a0617582a3a273827381732173762132a0a9406175a2732173a0738073975382a170519541973150314031762132a061a587a3a2732173a073a65376539143a0726352a371537143717031))).map Grid.toRows)
private def box27686_25_gram2185_run0 : Option (Grid 12) := box27686_25_gram2185_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2185_run0_eq : (box27686_25_gram2184_left.bind (run row27686Orientation.signs 32 0x76326371763163b996b8b39898b6967186b996b898b6617596718621762198a0617582a3a273827381732173762132a0a9406175a2732173a0738073975382a170519541973150314031762132a061a587a3a2732173a073a65376539143a0726352a371537143717031)) = box27686_25_gram2185_run0 := by decide +kernel

private def box27686_25_gram2185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2185_run0.bind (run row27686Orientation.signs 21 0x76326371763163b996b8b39898b6967186b996b898b6617596718621762198a0617582a3a27382738173))).map Grid.toRows)
private def box27686_25_gram2185_run32 : Option (Grid 12) := box27686_25_gram2185_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2185_run32_eq : (box27686_25_gram2185_run0.bind (run row27686Orientation.signs 21 0x76326371763163b996b8b39898b6967186b996b898b6617596718621762198a0617582a3a27382738173)) = box27686_25_gram2185_run32 := by decide +kernel

private theorem box27686_25_gram2185_run : box27686_25_gram2184_left.bind (run row27686Orientation.signs 53 0x76326371763163b996b8b39898b6967186b996b898b6617596718621762198a0617582a3a273827381732173762132a0a9406175a2732173a0738073975382a170519541973150314031762132a061a587a3a2732173a073a65376539143a0726352a371537143717031) = box27686_25_gram2185_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x76326371763163b996b8b39898b6967186b996b898b6617596718621762198a0617582a3a273827381732173762132a0a9406175a2732173a0738073975382a170519541973150314031762132a061a587a3a2732173a073a65376539143a0726352a371537143717031 box27686_25_gram2185_run0_eq (box27686_25_gram2185_run32_eq)

def box27686_25_gram2185 : Tree 12 := .close 53 0x76326371763163b996b8b39898b6967186b996b898b6617596718621762198a0617582a3a273827381732173762132a0a9406175a2732173a0738073975382a170519541973150314031762132a061a587a3a2732173a073a65376539143a0726352a371537143717031
private theorem box27686_25_gram2185_checked : box27686_25_gram2185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2184_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2185_run (by decide +kernel)

private def box27686_25_gram2186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2184_right.bind (run row27686Orientation.signs 32 0x71a3a382826132a086b996b898b66175a2738273217396718621762198a032a086b996b882a721a798b66175a273827381732173807387a196718621762198a032a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031))).map Grid.toRows)
private def box27686_25_gram2186_run0 : Option (Grid 12) := box27686_25_gram2186_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2186_run0_eq : (box27686_25_gram2184_right.bind (run row27686Orientation.signs 32 0x71a3a382826132a086b996b898b66175a2738273217396718621762198a032a086b996b882a721a798b66175a273827381732173807387a196718621762198a032a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031)) = box27686_25_gram2186_run0 := by decide +kernel

private def box27686_25_gram2186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2186_run0.bind (run row27686Orientation.signs 32 0x71a3a382826132a086b996b898b66175a2738273217396718621762198a032a086b996b882a721a798b66175a273827381732173807387a196718621762198a032a0a94021a7))).map Grid.toRows)
private def box27686_25_gram2186_run32 : Option (Grid 12) := box27686_25_gram2186_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2186_run32_eq : (box27686_25_gram2186_run0.bind (run row27686Orientation.signs 32 0x71a3a382826132a086b996b898b66175a2738273217396718621762198a032a086b996b882a721a798b66175a273827381732173807387a196718621762198a032a0a94021a7)) = box27686_25_gram2186_run32 := by decide +kernel

private def box27686_25_gram2186_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2186_run32.bind (run row27686Orientation.signs 3 0x71a3a3828261))).map Grid.toRows)
private def box27686_25_gram2186_run64 : Option (Grid 12) := box27686_25_gram2186_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2186_run64_eq : (box27686_25_gram2186_run32.bind (run row27686Orientation.signs 3 0x71a3a3828261)) = box27686_25_gram2186_run64 := by decide +kernel

private theorem box27686_25_gram2186_run : box27686_25_gram2184_right.bind (run row27686Orientation.signs 67 0x71a3a382826132a086b996b898b66175a2738273217396718621762198a032a086b996b882a721a798b66175a273827381732173807387a196718621762198a032a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031) = box27686_25_gram2186_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x71a3a382826132a086b996b898b66175a2738273217396718621762198a032a086b996b882a721a798b66175a273827381732173807387a196718621762198a032a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031 box27686_25_gram2186_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x71a3a382826132a086b996b898b66175a2738273217396718621762198a032a086b996b882a721a798b66175a273827381732173807387a196718621762198a032a0a94021a7 box27686_25_gram2186_run32_eq (box27686_25_gram2186_run64_eq))

def box27686_25_gram2186 : Tree 12 := .close 67 0x71a3a382826132a086b996b898b66175a2738273217396718621762198a032a086b996b882a721a798b66175a273827381732173807387a196718621762198a032a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a032a721a761a587a3a2732173a073a65376539143a0726352a371537143717031
private theorem box27686_25_gram2186_checked : box27686_25_gram2186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2184_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2186_run (by decide +kernel)

def box27686_25_gram2184 : Tree 12 := .split 17 0x32a0a273527332a0a0515031a2735471537132a0a273a073507387a175a1a471a371 3 7 (72814261636184) box27686_25_gram2185 box27686_25_gram2186
private theorem box27686_25_gram2184_checked : box27686_25_gram2184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2180_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2184_run box27686_25_gram2184_left_eq box27686_25_gram2184_right_eq box27686_25_gram2185_checked box27686_25_gram2186_checked

def box27686_25_gram2180 : Tree 12 := .split 4 0x63723270a0727031 1 10 (129203739988456) box27686_25_gram2181 box27686_25_gram2184
private theorem box27686_25_gram2180_checked : box27686_25_gram2180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2179_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2180_run box27686_25_gram2180_left_eq box27686_25_gram2180_right_eq box27686_25_gram2181_checked box27686_25_gram2184_checked

private def box27686_25_gram2187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2179_right.bind (run row27686Orientation.signs 9 0x632053713270a072607275a1547143717031))).map Grid.toRows)
private def box27686_25_gram2187_run0 : Option (Grid 12) := box27686_25_gram2187_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2187_run0_eq : (box27686_25_gram2179_right.bind (run row27686Orientation.signs 9 0x632053713270a072607275a1547143717031)) = box27686_25_gram2187_run0 := by decide +kernel

private theorem box27686_25_gram2187_run : box27686_25_gram2179_right.bind (run row27686Orientation.signs 9 0x632053713270a072607275a1547143717031) = box27686_25_gram2187_run0 :=
  box27686_25_gram2187_run0_eq

private def box27686_25_gram2187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2187_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2187_left : Option (Grid 12) := box27686_25_gram2187_leftRows.map Grid.ofRows
private theorem box27686_25_gram2187_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2187_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2187_left := by decide +kernel

private def box27686_25_gram2187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2187_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2187_right : Option (Grid 12) := box27686_25_gram2187_rightRows.map Grid.ofRows
private theorem box27686_25_gram2187_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2187_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2187_right := by decide +kernel

private def box27686_25_gram2188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2187_left.bind (run row27686Orientation.signs 21 0x6175762132a06175a27387a1762161a52173a6537653635232a087a3a2735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram2188_run0 : Option (Grid 12) := box27686_25_gram2188_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2188_run0_eq : (box27686_25_gram2187_left.bind (run row27686Orientation.signs 21 0x6175762132a06175a27387a1762161a52173a6537653635232a087a3a2735273a07375a154a1a471a371)) = box27686_25_gram2188_run0 := by decide +kernel

private theorem box27686_25_gram2188_run : box27686_25_gram2187_left.bind (run row27686Orientation.signs 21 0x6175762132a06175a27387a1762161a52173a6537653635232a087a3a2735273a07375a154a1a471a371) = box27686_25_gram2188_run0 :=
  box27686_25_gram2188_run0_eq

private def box27686_25_gram2188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2188_run0 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram2188_left : Option (Grid 12) := box27686_25_gram2188_leftRows.map Grid.ofRows
private theorem box27686_25_gram2188_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2188_run0 0 0 3 7 (72814261636184) false = box27686_25_gram2188_left := by decide +kernel

private def box27686_25_gram2188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2188_run0 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram2188_right : Option (Grid 12) := box27686_25_gram2188_rightRows.map Grid.ofRows
private theorem box27686_25_gram2188_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2188_run0 0 0 3 7 (72814261636184) true = box27686_25_gram2188_right := by decide +kernel

private def box27686_25_gram2189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2188_left.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b6967561758671762196b898b69675217332a096b898b66175a2738671762196b898b6617596b898b6967521738671762132a0984096b884a76175a273817321738073975387a19671954197318621762132a0984084a7a2738273817321738073914387a1403132a043a787a3a2738173a073a072a37153717031))).map Grid.toRows)
private def box27686_25_gram2189_run0 : Option (Grid 12) := box27686_25_gram2189_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2189_run0_eq : (box27686_25_gram2188_left.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b6967561758671762196b898b69675217332a096b898b66175a2738671762196b898b6617596b898b6967521738671762132a0984096b884a76175a273817321738073975387a19671954197318621762132a0984084a7a2738273817321738073914387a1403132a043a787a3a2738173a073a072a37153717031)) = box27686_25_gram2189_run0 := by decide +kernel

private def box27686_25_gram2189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2189_run0.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b6967561758671762196b898b69675217332a096b898b66175a2738671762196b898b6617596b898b6967521738671762132a0984096b884a76175))).map Grid.toRows)
private def box27686_25_gram2189_run32 : Option (Grid 12) := box27686_25_gram2189_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2189_run32_eq : (box27686_25_gram2189_run0.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b6967561758671762196b898b69675217332a096b898b66175a2738671762196b898b6617596b898b6967521738671762132a0984096b884a76175)) = box27686_25_gram2189_run32 := by decide +kernel

private def box27686_25_gram2189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2189_run32.bind (run row27686Orientation.signs 3 0x96b898b696b8))).map Grid.toRows)
private def box27686_25_gram2189_run64 : Option (Grid 12) := box27686_25_gram2189_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2189_run64_eq : (box27686_25_gram2189_run32.bind (run row27686Orientation.signs 3 0x96b898b696b8)) = box27686_25_gram2189_run64 := by decide +kernel

private theorem box27686_25_gram2189_run : box27686_25_gram2188_left.bind (run row27686Orientation.signs 67 0x96b898b696b898b696b898b6967561758671762196b898b69675217332a096b898b66175a2738671762196b898b6617596b898b6967521738671762132a0984096b884a76175a273817321738073975387a19671954197318621762132a0984084a7a2738273817321738073914387a1403132a043a787a3a2738173a073a072a37153717031) = box27686_25_gram2189_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x96b898b696b898b696b898b6967561758671762196b898b69675217332a096b898b66175a2738671762196b898b6617596b898b6967521738671762132a0984096b884a76175a273817321738073975387a19671954197318621762132a0984084a7a2738273817321738073914387a1403132a043a787a3a2738173a073a072a37153717031 box27686_25_gram2189_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x96b898b696b898b696b898b6967561758671762196b898b69675217332a096b898b66175a2738671762196b898b6617596b898b6967521738671762132a0984096b884a76175 box27686_25_gram2189_run32_eq (box27686_25_gram2189_run64_eq))

private def box27686_25_gram2189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2189_run64 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram2189_left : Option (Grid 12) := box27686_25_gram2189_leftRows.map Grid.ofRows
private theorem box27686_25_gram2189_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2189_run64 0 0 1 7 (-32805470775377) false = box27686_25_gram2189_left := by decide +kernel

private def box27686_25_gram2189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2189_run64 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram2189_right : Option (Grid 12) := box27686_25_gram2189_rightRows.map Grid.ofRows
private theorem box27686_25_gram2189_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2189_run64 0 0 1 7 (-32805470775377) true = box27686_25_gram2189_right := by decide +kernel

private def box27686_25_gram2190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2189_left.bind (run row27686Orientation.signs 14 0x826186b996b898b69675617582a39753954375a15471a37153714371))).map Grid.toRows)
private def box27686_25_gram2190_run0 : Option (Grid 12) := box27686_25_gram2190_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2190_run0_eq : (box27686_25_gram2189_left.bind (run row27686Orientation.signs 14 0x826186b996b898b69675617582a39753954375a15471a37153714371)) = box27686_25_gram2190_run0 := by decide +kernel

private theorem box27686_25_gram2190_run : box27686_25_gram2189_left.bind (run row27686Orientation.signs 14 0x826186b996b898b69675617582a39753954375a15471a37153714371) = box27686_25_gram2190_run0 :=
  box27686_25_gram2190_run0_eq

def box27686_25_gram2190 : Tree 12 := .close 14 0x826186b996b898b69675617582a39753954375a15471a37153714371
private theorem box27686_25_gram2190_checked : box27686_25_gram2190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2189_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2190_run (by decide +kernel)

private def box27686_25_gram2191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2189_right.bind (run row27686Orientation.signs 20 0x826186b996b898b69675617582a3a273817321739753954387a175a186715471a371537143717621))).map Grid.toRows)
private def box27686_25_gram2191_run0 : Option (Grid 12) := box27686_25_gram2191_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2191_run0_eq : (box27686_25_gram2189_right.bind (run row27686Orientation.signs 20 0x826186b996b898b69675617582a3a273817321739753954387a175a186715471a371537143717621)) = box27686_25_gram2191_run0 := by decide +kernel

private theorem box27686_25_gram2191_run : box27686_25_gram2189_right.bind (run row27686Orientation.signs 20 0x826186b996b898b69675617582a3a273817321739753954387a175a186715471a371537143717621) = box27686_25_gram2191_run0 :=
  box27686_25_gram2191_run0_eq

def box27686_25_gram2191 : Tree 12 := .close 20 0x826186b996b898b69675617582a3a273817321739753954387a175a186715471a371537143717621
private theorem box27686_25_gram2191_checked : box27686_25_gram2191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2189_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2191_run (by decide +kernel)

def box27686_25_gram2189 : Tree 12 := .split 67 0x96b898b696b898b696b898b6967561758671762196b898b69675217332a096b898b66175a2738671762196b898b6617596b898b6967521738671762132a0984096b884a76175a273817321738073975387a19671954197318621762132a0984084a7a2738273817321738073914387a1403132a043a787a3a2738173a073a072a37153717031 1 7 (-32805470775377) box27686_25_gram2190 box27686_25_gram2191
private theorem box27686_25_gram2189_checked : box27686_25_gram2189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2188_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2189_run box27686_25_gram2189_left_eq box27686_25_gram2189_right_eq box27686_25_gram2190_checked box27686_25_gram2191_checked

private def box27686_25_gram2192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2188_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675975386b996b898b69576867163717621984086b996b898b69675617521738671762184a032a0984096b898b696756175a273817321738073975387a186719541762198a084a032a0a940974084a76175a273817321738073914387a14031762132a043a787a3a27381732173a073a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram2192_run0 : Option (Grid 12) := box27686_25_gram2192_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2192_run0_eq : (box27686_25_gram2188_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675975386b996b898b69576867163717621984086b996b898b69675617521738671762184a032a0984096b898b696756175a273817321738073975387a186719541762198a084a032a0a940974084a76175a273817321738073914387a14031762132a043a787a3a27381732173a073a072a371537143717031)) = box27686_25_gram2192_run0 := by decide +kernel

private def box27686_25_gram2192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2192_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675975386b996b898b69576867163717621984086b996b898b69675617521738671762184a032a0984096b898b696756175a273817321738073))).map Grid.toRows)
private def box27686_25_gram2192_run32 : Option (Grid 12) := box27686_25_gram2192_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2192_run32_eq : (box27686_25_gram2192_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675975386b996b898b69576867163717621984086b996b898b69675617521738671762184a032a0984096b898b696756175a273817321738073)) = box27686_25_gram2192_run32 := by decide +kernel

private def box27686_25_gram2192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2192_run32.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_25_gram2192_run64 : Option (Grid 12) := box27686_25_gram2192_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2192_run64_eq : (box27686_25_gram2192_run32.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_25_gram2192_run64 := by decide +kernel

private theorem box27686_25_gram2192_run : box27686_25_gram2188_right.bind (run row27686Orientation.signs 65 0x63b996b8b39898b69675975386b996b898b69576867163717621984086b996b898b69675617521738671762184a032a0984096b898b696756175a273817321738073975387a186719541762198a084a032a0a940974084a76175a273817321738073914387a14031762132a043a787a3a27381732173a073a072a371537143717031) = box27686_25_gram2192_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x63b996b8b39898b69675975386b996b898b69576867163717621984086b996b898b69675617521738671762184a032a0984096b898b696756175a273817321738073975387a186719541762198a084a032a0a940974084a76175a273817321738073914387a14031762132a043a787a3a27381732173a073a072a371537143717031 box27686_25_gram2192_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b69675975386b996b898b69576867163717621984086b996b898b69675617521738671762184a032a0984096b898b696756175a273817321738073 box27686_25_gram2192_run32_eq (box27686_25_gram2192_run64_eq))

def box27686_25_gram2192 : Tree 12 := .close 65 0x63b996b8b39898b69675975386b996b898b69576867163717621984086b996b898b69675617521738671762184a032a0984096b898b696756175a273817321738073975387a186719541762198a084a032a0a940974084a76175a273817321738073914387a14031762132a043a787a3a27381732173a073a072a371537143717031
private theorem box27686_25_gram2192_checked : box27686_25_gram2192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2188_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2192_run (by decide +kernel)

def box27686_25_gram2188 : Tree 12 := .split 21 0x6175762132a06175a27387a1762161a52173a6537653635232a087a3a2735273a07375a154a1a471a371 3 7 (72814261636184) box27686_25_gram2189 box27686_25_gram2192
private theorem box27686_25_gram2188_checked : box27686_25_gram2188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2187_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2188_run box27686_25_gram2188_left_eq box27686_25_gram2188_right_eq box27686_25_gram2189_checked box27686_25_gram2192_checked

private def box27686_25_gram2193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2187_right.bind (run row27686Orientation.signs 28 0x32a0617587a3a273a372762132a0a273217332a0a051503161a5a2735073a653765363525341403132a043a7a2735273a07375a154a1a371))).map Grid.toRows)
private def box27686_25_gram2193_run0 : Option (Grid 12) := box27686_25_gram2193_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2193_run0_eq : (box27686_25_gram2187_right.bind (run row27686Orientation.signs 28 0x32a0617587a3a273a372762132a0a273217332a0a051503161a5a2735073a653765363525341403132a043a7a2735273a07375a154a1a371)) = box27686_25_gram2193_run0 := by decide +kernel

private theorem box27686_25_gram2193_run : box27686_25_gram2187_right.bind (run row27686Orientation.signs 28 0x32a0617587a3a273a372762132a0a273217332a0a051503161a5a2735073a653765363525341403132a043a7a2735273a07375a154a1a371) = box27686_25_gram2193_run0 :=
  box27686_25_gram2193_run0_eq

private def box27686_25_gram2193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2193_run0 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram2193_left : Option (Grid 12) := box27686_25_gram2193_leftRows.map Grid.ofRows
private theorem box27686_25_gram2193_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2193_run0 0 0 3 7 (72814261636184) false = box27686_25_gram2193_left := by decide +kernel

private def box27686_25_gram2193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2193_run0 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram2193_right : Option (Grid 12) := box27686_25_gram2193_rightRows.map Grid.ofRows
private theorem box27686_25_gram2193_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2193_run0 0 0 3 7 (72814261636184) true = box27686_25_gram2193_right := by decide +kernel

private def box27686_25_gram2194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2193_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597539541973186217621984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a787a3a27381732173a073a07287a1a37153717031))).map Grid.toRows)
private def box27686_25_gram2194_run0 : Option (Grid 12) := box27686_25_gram2194_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2194_run0_eq : (box27686_25_gram2193_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597539541973186217621984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a787a3a27381732173a073a07287a1a37153717031)) = box27686_25_gram2194_run0 := by decide +kernel

private def box27686_25_gram2194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2194_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696759753954197318621))).map Grid.toRows)
private def box27686_25_gram2194_run32 : Option (Grid 12) := box27686_25_gram2194_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2194_run32_eq : (box27686_25_gram2194_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696759753954197318621)) = box27686_25_gram2194_run32 := by decide +kernel

private theorem box27686_25_gram2194_run : box27686_25_gram2193_left.bind (run row27686Orientation.signs 40 0x86b996b898b6967597539541973186217621984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a787a3a27381732173a073a07287a1a37153717031) = box27686_25_gram2194_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b6967597539541973186217621984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a787a3a27381732173a073a07287a1a37153717031 box27686_25_gram2194_run0_eq (box27686_25_gram2194_run32_eq)

def box27686_25_gram2194 : Tree 12 := .close 40 0x86b996b898b6967597539541973186217621984084a782a721a7617587a382a380a3a273827381732173a07380739143a37287a14031762132a043a787a3a27381732173a073a07287a1a37153717031
private theorem box27686_25_gram2194_checked : box27686_25_gram2194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2193_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2194_run (by decide +kernel)

private def box27686_25_gram2195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2193_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759753954386719541762198402130321084a743a732a721a7617587a380a3a27381732173a07380739143a37287a1a3715371437170317621))).map Grid.toRows)
private def box27686_25_gram2195_run0 : Option (Grid 12) := box27686_25_gram2195_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2195_run0_eq : (box27686_25_gram2193_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759753954386719541762198402130321084a743a732a721a7617587a380a3a27381732173a07380739143a37287a1a3715371437170317621)) = box27686_25_gram2195_run0 := by decide +kernel

private theorem box27686_25_gram2195_run : box27686_25_gram2193_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759753954386719541762198402130321084a743a732a721a7617587a380a3a27381732173a07380739143a37287a1a3715371437170317621) = box27686_25_gram2195_run0 :=
  box27686_25_gram2195_run0_eq

def box27686_25_gram2195 : Tree 12 := .close 32 0x86b996b898b696759753954386719541762198402130321084a743a732a721a7617587a380a3a27381732173a07380739143a37287a1a3715371437170317621
private theorem box27686_25_gram2195_checked : box27686_25_gram2195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2193_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2195_run (by decide +kernel)

def box27686_25_gram2193 : Tree 12 := .split 28 0x32a0617587a3a273a372762132a0a273217332a0a051503161a5a2735073a653765363525341403132a043a7a2735273a07375a154a1a371 3 7 (72814261636184) box27686_25_gram2194 box27686_25_gram2195
private theorem box27686_25_gram2193_checked : box27686_25_gram2193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2187_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2193_run box27686_25_gram2193_left_eq box27686_25_gram2193_right_eq box27686_25_gram2194_checked box27686_25_gram2195_checked

def box27686_25_gram2187 : Tree 12 := .split 9 0x632053713270a072607275a1547143717031 1 10 (129203739988456) box27686_25_gram2188 box27686_25_gram2193
private theorem box27686_25_gram2187_checked : box27686_25_gram2187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2179_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2187_run box27686_25_gram2187_left_eq box27686_25_gram2187_right_eq box27686_25_gram2188_checked box27686_25_gram2193_checked

def box27686_25_gram2179 : Tree 12 := .split 2 0x43a7a371 1 7 (-38475957199676) box27686_25_gram2180 box27686_25_gram2187
theorem box27686_25_gram2179_checked : box27686_25_gram2179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2178_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2179_run box27686_25_gram2179_left_eq box27686_25_gram2179_right_eq box27686_25_gram2180_checked box27686_25_gram2187_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
