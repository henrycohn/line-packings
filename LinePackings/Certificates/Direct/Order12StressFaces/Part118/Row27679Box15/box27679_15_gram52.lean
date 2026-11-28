module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

/-! # Gram checks for row 27679 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram51_left.bind (run row27679Orientation.signs 3 0x827197417541))).map Grid.toRows)
private def box27679_15_gram52_run0 : Option (Grid 12) := box27679_15_gram52_run0Rows.map Grid.ofRows
private theorem box27679_15_gram52_run0_eq : (box27679_15_gram51_left.bind (run row27679Orientation.signs 3 0x827197417541)) = box27679_15_gram52_run0 := by decide +kernel

private theorem box27679_15_gram52_run : box27679_15_gram51_left.bind (run row27679Orientation.signs 3 0x827197417541) = box27679_15_gram52_run0 :=
  box27679_15_gram52_run0_eq

private def box27679_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram52_run0 0 0 3 4 (135781535906447) false).map Grid.toRows)
private def box27679_15_gram52_left : Option (Grid 12) := box27679_15_gram52_leftRows.map Grid.ofRows
private theorem box27679_15_gram52_left_eq : splitChild? row27679Orientation.signs box27679_15_gram52_run0 0 0 3 4 (135781535906447) false = box27679_15_gram52_left := by decide +kernel

private def box27679_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram52_run0 0 0 3 4 (135781535906447) true).map Grid.toRows)
private def box27679_15_gram52_right : Option (Grid 12) := box27679_15_gram52_rightRows.map Grid.ofRows
private theorem box27679_15_gram52_right_eq : splitChild? row27679Orientation.signs box27679_15_gram52_run0 0 0 3 4 (135781535906447) true = box27679_15_gram52_right := by decide +kernel

private def box27679_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram52_left.bind (run row27679Orientation.signs 31 0xa375a17575a35341a387a375a1325471a821a17575a321303210a387a354a4715471a82121303210a1757563a17253412130a39754713271754173415431))).map Grid.toRows)
private def box27679_15_gram53_run0 : Option (Grid 12) := box27679_15_gram53_run0Rows.map Grid.ofRows
private theorem box27679_15_gram53_run0_eq : (box27679_15_gram52_left.bind (run row27679Orientation.signs 31 0xa375a17575a35341a387a375a1325471a821a17575a321303210a387a354a4715471a82121303210a1757563a17253412130a39754713271754173415431)) = box27679_15_gram53_run0 := by decide +kernel

private theorem box27679_15_gram53_run : box27679_15_gram52_left.bind (run row27679Orientation.signs 31 0xa375a17575a35341a387a375a1325471a821a17575a321303210a387a354a4715471a82121303210a1757563a17253412130a39754713271754173415431) = box27679_15_gram53_run0 :=
  box27679_15_gram53_run0_eq

private def box27679_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram53_run0 0 0 1 7 (-120526528904053) false).map Grid.toRows)
private def box27679_15_gram53_left : Option (Grid 12) := box27679_15_gram53_leftRows.map Grid.ofRows
private theorem box27679_15_gram53_left_eq : splitChild? row27679Orientation.signs box27679_15_gram53_run0 0 0 1 7 (-120526528904053) false = box27679_15_gram53_left := by decide +kernel

private def box27679_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram53_run0 0 0 1 7 (-120526528904053) true).map Grid.toRows)
private def box27679_15_gram53_right : Option (Grid 12) := box27679_15_gram53_rightRows.map Grid.ofRows
private theorem box27679_15_gram53_right_eq : splitChild? row27679Orientation.signs box27679_15_gram53_run0 0 0 1 7 (-120526528904053) true = box27679_15_gram53_right := by decide +kernel

private def box27679_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram53_left.bind (run row27679Orientation.signs 10 0xa38773a5a37575a353a7a387a37575417341a821))).map Grid.toRows)
private def box27679_15_gram54_run0 : Option (Grid 12) := box27679_15_gram54_run0Rows.map Grid.ofRows
private theorem box27679_15_gram54_run0_eq : (box27679_15_gram53_left.bind (run row27679Orientation.signs 10 0xa38773a5a37575a353a7a387a37575417341a821)) = box27679_15_gram54_run0 := by decide +kernel

private theorem box27679_15_gram54_run : box27679_15_gram53_left.bind (run row27679Orientation.signs 10 0xa38773a5a37575a353a7a387a37575417341a821) = box27679_15_gram54_run0 :=
  box27679_15_gram54_run0_eq

def box27679_15_gram54 : Tree 12 := .close 10 0xa38773a5a37575a353a7a387a37575417341a821
private theorem box27679_15_gram54_checked : box27679_15_gram54.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram54_run (by decide +kernel)

private def box27679_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram53_right.bind (run row27679Orientation.signs 16 0xa38773a5a375a85475a3a453a471547185a753a7a387a375a17575a37341a821))).map Grid.toRows)
private def box27679_15_gram55_run0 : Option (Grid 12) := box27679_15_gram55_run0Rows.map Grid.ofRows
private theorem box27679_15_gram55_run0_eq : (box27679_15_gram53_right.bind (run row27679Orientation.signs 16 0xa38773a5a375a85475a3a453a471547185a753a7a387a375a17575a37341a821)) = box27679_15_gram55_run0 := by decide +kernel

private theorem box27679_15_gram55_run : box27679_15_gram53_right.bind (run row27679Orientation.signs 16 0xa38773a5a375a85475a3a453a471547185a753a7a387a375a17575a37341a821) = box27679_15_gram55_run0 :=
  box27679_15_gram55_run0_eq

def box27679_15_gram55 : Tree 12 := .close 16 0xa38773a5a375a85475a3a453a471547185a753a7a387a375a17575a37341a821
private theorem box27679_15_gram55_checked : box27679_15_gram55.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram55_run (by decide +kernel)

def box27679_15_gram53 : Tree 12 := .split 31 0xa375a17575a35341a387a375a1325471a821a17575a321303210a387a354a4715471a82121303210a1757563a17253412130a39754713271754173415431 1 7 (-120526528904053) box27679_15_gram54 box27679_15_gram55
private theorem box27679_15_gram53_checked : box27679_15_gram53.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram53_run box27679_15_gram53_left_eq box27679_15_gram53_right_eq box27679_15_gram54_checked box27679_15_gram55_checked

private def box27679_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram52_right.bind (run row27679Orientation.signs 1 0x9143))).map Grid.toRows)
private def box27679_15_gram56_run0 : Option (Grid 12) := box27679_15_gram56_run0Rows.map Grid.ofRows
private theorem box27679_15_gram56_run0_eq : (box27679_15_gram52_right.bind (run row27679Orientation.signs 1 0x9143)) = box27679_15_gram56_run0 := by decide +kernel

private theorem box27679_15_gram56_run : box27679_15_gram52_right.bind (run row27679Orientation.signs 1 0x9143) = box27679_15_gram56_run0 :=
  box27679_15_gram56_run0_eq

private def box27679_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram56_run0 0 0 1 7 (-120526528904053) false).map Grid.toRows)
private def box27679_15_gram56_left : Option (Grid 12) := box27679_15_gram56_leftRows.map Grid.ofRows
private theorem box27679_15_gram56_left_eq : splitChild? row27679Orientation.signs box27679_15_gram56_run0 0 0 1 7 (-120526528904053) false = box27679_15_gram56_left := by decide +kernel

private def box27679_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram56_run0 0 0 1 7 (-120526528904053) true).map Grid.toRows)
private def box27679_15_gram56_right : Option (Grid 12) := box27679_15_gram56_rightRows.map Grid.ofRows
private theorem box27679_15_gram56_right_eq : splitChild? row27679Orientation.signs box27679_15_gram56_run0 0 0 1 7 (-120526528904053) true = box27679_15_gram56_right := by decide +kernel

private def box27679_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram56_left.bind (run row27679Orientation.signs 32 0x6397a175a354a05461737653a471547153415031762121303210a38761737563a17254715341a8217621213032106397a17576217521213032106173526376535471534150417621752121303210a397617321735263547182713271974175417341))).map Grid.toRows)
private def box27679_15_gram57_run0 : Option (Grid 12) := box27679_15_gram57_run0Rows.map Grid.ofRows
private theorem box27679_15_gram57_run0_eq : (box27679_15_gram56_left.bind (run row27679Orientation.signs 32 0x6397a175a354a05461737653a471547153415031762121303210a38761737563a17254715341a8217621213032106397a17576217521213032106173526376535471534150417621752121303210a397617321735263547182713271974175417341)) = box27679_15_gram57_run0 := by decide +kernel

private def box27679_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram57_run0.bind (run row27679Orientation.signs 17 0x6397a175a354a05461737653a471547153415031762121303210a38761737563a172))).map Grid.toRows)
private def box27679_15_gram57_run32 : Option (Grid 12) := box27679_15_gram57_run32Rows.map Grid.ofRows
private theorem box27679_15_gram57_run32_eq : (box27679_15_gram57_run0.bind (run row27679Orientation.signs 17 0x6397a175a354a05461737653a471547153415031762121303210a38761737563a172)) = box27679_15_gram57_run32 := by decide +kernel

private theorem box27679_15_gram57_run : box27679_15_gram56_left.bind (run row27679Orientation.signs 49 0x6397a175a354a05461737653a471547153415031762121303210a38761737563a17254715341a8217621213032106397a17576217521213032106173526376535471534150417621752121303210a397617321735263547182713271974175417341) = box27679_15_gram57_run32 :=
  run_from_eq row27679Orientation.signs 32 17 0x6397a175a354a05461737653a471547153415031762121303210a38761737563a17254715341a8217621213032106397a17576217521213032106173526376535471534150417621752121303210a397617321735263547182713271974175417341 box27679_15_gram57_run0_eq (box27679_15_gram57_run32_eq)

private def box27679_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram57_run32 0 0 3 4 (140426562714525) false).map Grid.toRows)
private def box27679_15_gram57_left : Option (Grid 12) := box27679_15_gram57_leftRows.map Grid.ofRows
private theorem box27679_15_gram57_left_eq : splitChild? row27679Orientation.signs box27679_15_gram57_run32 0 0 3 4 (140426562714525) false = box27679_15_gram57_left := by decide +kernel

private def box27679_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram57_run32 0 0 3 4 (140426562714525) true).map Grid.toRows)
private def box27679_15_gram57_right : Option (Grid 12) := box27679_15_gram57_rightRows.map Grid.ofRows
private theorem box27679_15_gram57_right_eq : splitChild? row27679Orientation.signs box27679_15_gram57_run32 0 0 3 4 (140426562714525) true = box27679_15_gram57_right := by decide +kernel

private def box27679_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram57_left.bind (run row27679Orientation.signs 32 0xa0b9b0a9b0a7b084a054a073a453a971a471547197417521a9b0b790b49097408430213053a7a387a175b084a054b083a473a0738073756352639143904380437632a9713271754173415341704154314031))).map Grid.toRows)
private def box27679_15_gram58_run0 : Option (Grid 12) := box27679_15_gram58_run0Rows.map Grid.ofRows
private theorem box27679_15_gram58_run0_eq : (box27679_15_gram57_left.bind (run row27679Orientation.signs 32 0xa0b9b0a9b0a7b084a054a073a453a971a471547197417521a9b0b790b49097408430213053a7a387a175b084a054b083a473a0738073756352639143904380437632a9713271754173415341704154314031)) = box27679_15_gram58_run0 := by decide +kernel

private def box27679_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram58_run0.bind (run row27679Orientation.signs 9 0xa0b9b0a9b0a7b084a054a073a453a971a471))).map Grid.toRows)
private def box27679_15_gram58_run32 : Option (Grid 12) := box27679_15_gram58_run32Rows.map Grid.ofRows
private theorem box27679_15_gram58_run32_eq : (box27679_15_gram58_run0.bind (run row27679Orientation.signs 9 0xa0b9b0a9b0a7b084a054a073a453a971a471)) = box27679_15_gram58_run32 := by decide +kernel

private theorem box27679_15_gram58_run : box27679_15_gram57_left.bind (run row27679Orientation.signs 41 0xa0b9b0a9b0a7b084a054a073a453a971a471547197417521a9b0b790b49097408430213053a7a387a175b084a054b083a473a0738073756352639143904380437632a9713271754173415341704154314031) = box27679_15_gram58_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0xa0b9b0a9b0a7b084a054a073a453a971a471547197417521a9b0b790b49097408430213053a7a387a175b084a054b083a473a0738073756352639143904380437632a9713271754173415341704154314031 box27679_15_gram58_run0_eq (box27679_15_gram58_run32_eq)

def box27679_15_gram58 : Tree 12 := .close 41 0xa0b9b0a9b0a7b084a054a073a453a971a471547197417521a9b0b790b49097408430213053a7a387a175b084a054b083a473a0738073756352639143904380437632a9713271754173415341704154314031
private theorem box27679_15_gram58_checked : box27679_15_gram58.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram58_run (by decide +kernel)

private def box27679_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram57_right.bind (run row27679Orientation.signs 32 0x71bab1a7b7a5a175b5435471b790b49075bab5a7b3a7b0a7b7a5a375a05475a3a473a073b543a47154719741b790b4909740a387a175b384b084b193b083a173807375639143904380437341534170414031a8217621))).map Grid.toRows)
private def box27679_15_gram59_run0 : Option (Grid 12) := box27679_15_gram59_run0Rows.map Grid.ofRows
private theorem box27679_15_gram59_run0_eq : (box27679_15_gram57_right.bind (run row27679Orientation.signs 32 0x71bab1a7b7a5a175b5435471b790b49075bab5a7b3a7b0a7b7a5a375a05475a3a473a073b543a47154719741b790b4909740a387a175b384b084b193b083a173807375639143904380437341534170414031a8217621)) = box27679_15_gram59_run0 := by decide +kernel

private def box27679_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram59_run0.bind (run row27679Orientation.signs 11 0x71bab1a7b7a5a175b5435471b790b49075bab5a7b3a7))).map Grid.toRows)
private def box27679_15_gram59_run32 : Option (Grid 12) := box27679_15_gram59_run32Rows.map Grid.ofRows
private theorem box27679_15_gram59_run32_eq : (box27679_15_gram59_run0.bind (run row27679Orientation.signs 11 0x71bab1a7b7a5a175b5435471b790b49075bab5a7b3a7)) = box27679_15_gram59_run32 := by decide +kernel

private theorem box27679_15_gram59_run : box27679_15_gram57_right.bind (run row27679Orientation.signs 43 0x71bab1a7b7a5a175b5435471b790b49075bab5a7b3a7b0a7b7a5a375a05475a3a473a073b543a47154719741b790b4909740a387a175b384b084b193b083a173807375639143904380437341534170414031a8217621) = box27679_15_gram59_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x71bab1a7b7a5a175b5435471b790b49075bab5a7b3a7b0a7b7a5a375a05475a3a473a073b543a47154719741b790b4909740a387a175b384b084b193b083a173807375639143904380437341534170414031a8217621 box27679_15_gram59_run0_eq (box27679_15_gram59_run32_eq)

def box27679_15_gram59 : Tree 12 := .close 43 0x71bab1a7b7a5a175b5435471b790b49075bab5a7b3a7b0a7b7a5a375a05475a3a473a073b543a47154719741b790b4909740a387a175b384b084b193b083a173807375639143904380437341534170414031a8217621
private theorem box27679_15_gram59_checked : box27679_15_gram59.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram59_run (by decide +kernel)

def box27679_15_gram57 : Tree 12 := .split 49 0x6397a175a354a05461737653a471547153415031762121303210a38761737563a17254715341a8217621213032106397a17576217521213032106173526376535471534150417621752121303210a397617321735263547182713271974175417341 3 4 (140426562714525) box27679_15_gram58 box27679_15_gram59
private theorem box27679_15_gram57_checked : box27679_15_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram57_run box27679_15_gram57_left_eq box27679_15_gram57_right_eq box27679_15_gram58_checked box27679_15_gram59_checked

private def box27679_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram56_right.bind (run row27679Orientation.signs 9 0x5471321021303210a3877563213032717341))).map Grid.toRows)
private def box27679_15_gram60_run0 : Option (Grid 12) := box27679_15_gram60_run0Rows.map Grid.ofRows
private theorem box27679_15_gram60_run0_eq : (box27679_15_gram56_right.bind (run row27679Orientation.signs 9 0x5471321021303210a3877563213032717341)) = box27679_15_gram60_run0 := by decide +kernel

private theorem box27679_15_gram60_run : box27679_15_gram56_right.bind (run row27679Orientation.signs 9 0x5471321021303210a3877563213032717341) = box27679_15_gram60_run0 :=
  box27679_15_gram60_run0_eq

private def box27679_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram60_run0 0 0 3 4 (140426562714525) false).map Grid.toRows)
private def box27679_15_gram60_left : Option (Grid 12) := box27679_15_gram60_leftRows.map Grid.ofRows
private theorem box27679_15_gram60_left_eq : splitChild? row27679Orientation.signs box27679_15_gram60_run0 0 0 3 4 (140426562714525) false = box27679_15_gram60_left := by decide +kernel

private def box27679_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram60_run0 0 0 3 4 (140426562714525) true).map Grid.toRows)
private def box27679_15_gram60_right : Option (Grid 12) := box27679_15_gram60_rightRows.map Grid.ofRows
private theorem box27679_15_gram60_right_eq : splitChild? row27679Orientation.signs box27679_15_gram60_run0 0 0 3 4 (140426562714525) true = box27679_15_gram60_right := by decide +kernel

private def box27679_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram60_left.bind (run row27679Orientation.signs 32 0xa875a8b485b4b5a475a38573a453a4715471b4908540b5a953a7a387a975a375a175a17475a3a45395715471a821a9b053a7a387a095a375a175b084a05475a3a973a073a9719571a4715471a07197415031a821a321b490843081302130a397a387a175a8b4b084b083a473827380737563914390438043a07232717541734153417041504154314031))).map Grid.toRows)
private def box27679_15_gram61_run0 : Option (Grid 12) := box27679_15_gram61_run0Rows.map Grid.ofRows
private theorem box27679_15_gram61_run0_eq : (box27679_15_gram60_left.bind (run row27679Orientation.signs 32 0xa875a8b485b4b5a475a38573a453a4715471b4908540b5a953a7a387a975a375a175a17475a3a45395715471a821a9b053a7a387a095a375a175b084a05475a3a973a073a9719571a4715471a07197415031a821a321b490843081302130a397a387a175a8b4b084b083a473827380737563914390438043a07232717541734153417041504154314031)) = box27679_15_gram61_run0 := by decide +kernel

private def box27679_15_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram61_run0.bind (run row27679Orientation.signs 32 0xa875a8b485b4b5a475a38573a453a4715471b4908540b5a953a7a387a975a375a175a17475a3a45395715471a821a9b053a7a387a095a375a175b084a05475a3a973a073a9719571a471))).map Grid.toRows)
private def box27679_15_gram61_run32 : Option (Grid 12) := box27679_15_gram61_run32Rows.map Grid.ofRows
private theorem box27679_15_gram61_run32_eq : (box27679_15_gram61_run0.bind (run row27679Orientation.signs 32 0xa875a8b485b4b5a475a38573a453a4715471b4908540b5a953a7a387a975a375a175a17475a3a45395715471a821a9b053a7a387a095a375a175b084a05475a3a973a073a9719571a471)) = box27679_15_gram61_run32 := by decide +kernel

private def box27679_15_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram61_run32.bind (run row27679Orientation.signs 5 0xa875a8b485b4b5a475a3))).map Grid.toRows)
private def box27679_15_gram61_run64 : Option (Grid 12) := box27679_15_gram61_run64Rows.map Grid.ofRows
private theorem box27679_15_gram61_run64_eq : (box27679_15_gram61_run32.bind (run row27679Orientation.signs 5 0xa875a8b485b4b5a475a3)) = box27679_15_gram61_run64 := by decide +kernel

private theorem box27679_15_gram61_run : box27679_15_gram60_left.bind (run row27679Orientation.signs 69 0xa875a8b485b4b5a475a38573a453a4715471b4908540b5a953a7a387a975a375a175a17475a3a45395715471a821a9b053a7a387a095a375a175b084a05475a3a973a073a9719571a4715471a07197415031a821a321b490843081302130a397a387a175a8b4b084b083a473827380737563914390438043a07232717541734153417041504154314031) = box27679_15_gram61_run64 :=
  run_from_eq row27679Orientation.signs 32 37 0xa875a8b485b4b5a475a38573a453a4715471b4908540b5a953a7a387a975a375a175a17475a3a45395715471a821a9b053a7a387a095a375a175b084a05475a3a973a073a9719571a4715471a07197415031a821a321b490843081302130a397a387a175a8b4b084b083a473827380737563914390438043a07232717541734153417041504154314031 box27679_15_gram61_run0_eq (run_from_eq row27679Orientation.signs 32 5 0xa875a8b485b4b5a475a38573a453a4715471b4908540b5a953a7a387a975a375a175a17475a3a45395715471a821a9b053a7a387a095a375a175b084a05475a3a973a073a9719571a471 box27679_15_gram61_run32_eq (box27679_15_gram61_run64_eq))

def box27679_15_gram61 : Tree 12 := .close 69 0xa875a8b485b4b5a475a38573a453a4715471b4908540b5a953a7a387a975a375a175a17475a3a45395715471a821a9b053a7a387a095a375a175b084a05475a3a973a073a9719571a4715471a07197415031a821a321b490843081302130a397a387a175a8b4b084b083a473827380737563914390438043a07232717541734153417041504154314031
private theorem box27679_15_gram61_checked : box27679_15_gram61.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram61_run (by decide +kernel)

private def box27679_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram60_right.bind (run row27679Orientation.signs 32 0xb783b741b341b1a0b490a0b9b0a9a175b084b054a05475a3a971a47154715341a9b0a4b0b490a190a3b9a0b9b5a9a375a175a05475a3b083a453a971a4715471a9b0b3a7a095a375a17575a3a173a073a9715341a9b0a387a375a175b084a854a054a473a0739571a47154715341a321b490854075ba85a7a387a175b084b5435043a1325471b790321075baa897b54354719741b790b4909840974084302130a397a387a8b4b384b084b193b083a973a47380737563914390438043a07232717341534170414031))).map Grid.toRows)
private def box27679_15_gram62_run0 : Option (Grid 12) := box27679_15_gram62_run0Rows.map Grid.ofRows
private theorem box27679_15_gram62_run0_eq : (box27679_15_gram60_right.bind (run row27679Orientation.signs 32 0xb783b741b341b1a0b490a0b9b0a9a175b084b054a05475a3a971a47154715341a9b0a4b0b490a190a3b9a0b9b5a9a375a175a05475a3b083a453a971a4715471a9b0b3a7a095a375a17575a3a173a073a9715341a9b0a387a375a175b084a854a054a473a0739571a47154715341a321b490854075ba85a7a387a175b084b5435043a1325471b790321075baa897b54354719741b790b4909840974084302130a397a387a8b4b384b084b193b083a973a47380737563914390438043a07232717341534170414031)) = box27679_15_gram62_run0 := by decide +kernel

private def box27679_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram62_run0.bind (run row27679Orientation.signs 32 0xb783b741b341b1a0b490a0b9b0a9a175b084b054a05475a3a971a47154715341a9b0a4b0b490a190a3b9a0b9b5a9a375a175a05475a3b083a453a971a4715471a9b0b3a7a095a375a17575a3a173a073a9715341a9b0a387a375a175b084a854a054a473a0739571a47154715341a321b490854075ba85a7a387a175b084b5435043a1325471b790))).map Grid.toRows)
private def box27679_15_gram62_run32 : Option (Grid 12) := box27679_15_gram62_run32Rows.map Grid.ofRows
private theorem box27679_15_gram62_run32_eq : (box27679_15_gram62_run0.bind (run row27679Orientation.signs 32 0xb783b741b341b1a0b490a0b9b0a9a175b084b054a05475a3a971a47154715341a9b0a4b0b490a190a3b9a0b9b5a9a375a175a05475a3b083a453a971a4715471a9b0b3a7a095a375a17575a3a173a073a9715341a9b0a387a375a175b084a854a054a473a0739571a47154715341a321b490854075ba85a7a387a175b084b5435043a1325471b790)) = box27679_15_gram62_run32 := by decide +kernel

private def box27679_15_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram62_run32.bind (run row27679Orientation.signs 32 0xb783b741b341b1a0b490a0b9b0a9a175b084b054a05475a3a971a47154715341a9b0a4b0b490a190a3b9a0b9b5a9a375a175a05475a3b083a453a971a4715471a9b0b3a7a095a375))).map Grid.toRows)
private def box27679_15_gram62_run64 : Option (Grid 12) := box27679_15_gram62_run64Rows.map Grid.ofRows
private theorem box27679_15_gram62_run64_eq : (box27679_15_gram62_run32.bind (run row27679Orientation.signs 32 0xb783b741b341b1a0b490a0b9b0a9a175b084b054a05475a3a971a47154715341a9b0a4b0b490a190a3b9a0b9b5a9a375a175a05475a3b083a453a971a4715471a9b0b3a7a095a375)) = box27679_15_gram62_run64 := by decide +kernel

private def box27679_15_gram62_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram62_run64.bind (run row27679Orientation.signs 4 0xb783b741b341b1a0))).map Grid.toRows)
private def box27679_15_gram62_run96 : Option (Grid 12) := box27679_15_gram62_run96Rows.map Grid.ofRows
private theorem box27679_15_gram62_run96_eq : (box27679_15_gram62_run64.bind (run row27679Orientation.signs 4 0xb783b741b341b1a0)) = box27679_15_gram62_run96 := by decide +kernel

private theorem box27679_15_gram62_run : box27679_15_gram60_right.bind (run row27679Orientation.signs 100 0xb783b741b341b1a0b490a0b9b0a9a175b084b054a05475a3a971a47154715341a9b0a4b0b490a190a3b9a0b9b5a9a375a175a05475a3b083a453a971a4715471a9b0b3a7a095a375a17575a3a173a073a9715341a9b0a387a375a175b084a854a054a473a0739571a47154715341a321b490854075ba85a7a387a175b084b5435043a1325471b790321075baa897b54354719741b790b4909840974084302130a397a387a8b4b384b084b193b083a973a47380737563914390438043a07232717341534170414031) = box27679_15_gram62_run96 :=
  run_from_eq row27679Orientation.signs 32 68 0xb783b741b341b1a0b490a0b9b0a9a175b084b054a05475a3a971a47154715341a9b0a4b0b490a190a3b9a0b9b5a9a375a175a05475a3b083a453a971a4715471a9b0b3a7a095a375a17575a3a173a073a9715341a9b0a387a375a175b084a854a054a473a0739571a47154715341a321b490854075ba85a7a387a175b084b5435043a1325471b790321075baa897b54354719741b790b4909840974084302130a397a387a8b4b384b084b193b083a973a47380737563914390438043a07232717341534170414031 box27679_15_gram62_run0_eq (run_from_eq row27679Orientation.signs 32 36 0xb783b741b341b1a0b490a0b9b0a9a175b084b054a05475a3a971a47154715341a9b0a4b0b490a190a3b9a0b9b5a9a375a175a05475a3b083a453a971a4715471a9b0b3a7a095a375a17575a3a173a073a9715341a9b0a387a375a175b084a854a054a473a0739571a47154715341a321b490854075ba85a7a387a175b084b5435043a1325471b790 box27679_15_gram62_run32_eq (run_from_eq row27679Orientation.signs 32 4 0xb783b741b341b1a0b490a0b9b0a9a175b084b054a05475a3a971a47154715341a9b0a4b0b490a190a3b9a0b9b5a9a375a175a05475a3b083a453a971a4715471a9b0b3a7a095a375 box27679_15_gram62_run64_eq (box27679_15_gram62_run96_eq)))

def box27679_15_gram62 : Tree 12 := .close 100 0xb783b741b341b1a0b490a0b9b0a9a175b084b054a05475a3a971a47154715341a9b0a4b0b490a190a3b9a0b9b5a9a375a175a05475a3b083a453a971a4715471a9b0b3a7a095a375a17575a3a173a073a9715341a9b0a387a375a175b084a854a054a473a0739571a47154715341a321b490854075ba85a7a387a175b084b5435043a1325471b790321075baa897b54354719741b790b4909840974084302130a397a387a8b4b384b084b193b083a973a47380737563914390438043a07232717341534170414031
private theorem box27679_15_gram62_checked : box27679_15_gram62.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram62_run (by decide +kernel)

def box27679_15_gram60 : Tree 12 := .split 9 0x5471321021303210a3877563213032717341 3 4 (140426562714525) box27679_15_gram61 box27679_15_gram62
private theorem box27679_15_gram60_checked : box27679_15_gram60.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram60_run box27679_15_gram60_left_eq box27679_15_gram60_right_eq box27679_15_gram61_checked box27679_15_gram62_checked

def box27679_15_gram56 : Tree 12 := .split 1 0x9143 1 7 (-120526528904053) box27679_15_gram57 box27679_15_gram60
private theorem box27679_15_gram56_checked : box27679_15_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram56_run box27679_15_gram56_left_eq box27679_15_gram56_right_eq box27679_15_gram57_checked box27679_15_gram60_checked

def box27679_15_gram52 : Tree 12 := .split 3 0x827197417541 3 4 (135781535906447) box27679_15_gram53 box27679_15_gram56
theorem box27679_15_gram52_checked : box27679_15_gram52.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram52_run box27679_15_gram52_left_eq box27679_15_gram52_right_eq box27679_15_gram53_checked box27679_15_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
