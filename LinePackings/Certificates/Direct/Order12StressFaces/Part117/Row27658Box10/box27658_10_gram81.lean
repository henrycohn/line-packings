module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box10.Bounds

/-! # Gram checks for row 27658 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram53_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
private def box27658_10_gram81_run0 : Option (Grid 12) := box27658_10_gram81_run0Rows.map Grid.ofRows
private theorem box27658_10_gram81_run0_eq : (box27658_10_gram53_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_10_gram81_run0 := by decide +kernel

private theorem box27658_10_gram81_run : box27658_10_gram53_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_10_gram81_run0 :=
  box27658_10_gram81_run0_eq

private def box27658_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram81_run0 0 0 1 7 (-103645249932293) false).map Grid.toRows)
private def box27658_10_gram81_left : Option (Grid 12) := box27658_10_gram81_leftRows.map Grid.ofRows
private theorem box27658_10_gram81_left_eq : splitChild? row27658Orientation.signs box27658_10_gram81_run0 0 0 1 7 (-103645249932293) false = box27658_10_gram81_left := by decide +kernel

private def box27658_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram81_run0 0 0 1 7 (-103645249932293) true).map Grid.toRows)
private def box27658_10_gram81_right : Option (Grid 12) := box27658_10_gram81_rightRows.map Grid.ofRows
private theorem box27658_10_gram81_right_eq : splitChild? row27658Orientation.signs box27658_10_gram81_run0 0 0 1 7 (-103645249932293) true = box27658_10_gram81_right := by decide +kernel

private def box27658_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram81_left.bind (run row27658Orientation.signs 3 0x435054715071))).map Grid.toRows)
private def box27658_10_gram82_run0 : Option (Grid 12) := box27658_10_gram82_run0Rows.map Grid.ofRows
private theorem box27658_10_gram82_run0_eq : (box27658_10_gram81_left.bind (run row27658Orientation.signs 3 0x435054715071)) = box27658_10_gram82_run0 := by decide +kernel

private theorem box27658_10_gram82_run : box27658_10_gram81_left.bind (run row27658Orientation.signs 3 0x435054715071) = box27658_10_gram82_run0 :=
  box27658_10_gram82_run0_eq

private def box27658_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram82_run0 0 0 0 7 (102383735640850) false).map Grid.toRows)
private def box27658_10_gram82_left : Option (Grid 12) := box27658_10_gram82_leftRows.map Grid.ofRows
private theorem box27658_10_gram82_left_eq : splitChild? row27658Orientation.signs box27658_10_gram82_run0 0 0 0 7 (102383735640850) false = box27658_10_gram82_left := by decide +kernel

private def box27658_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram82_run0 0 0 0 7 (102383735640850) true).map Grid.toRows)
private def box27658_10_gram82_right : Option (Grid 12) := box27658_10_gram82_rightRows.map Grid.ofRows
private theorem box27658_10_gram82_right_eq : splitChild? row27658Orientation.signs box27658_10_gram82_run0 0 0 0 7 (102383735640850) true = box27658_10_gram82_right := by decide +kernel

private def box27658_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram82_left.bind (run row27658Orientation.signs 7 0x5341403195407632437132707310))).map Grid.toRows)
private def box27658_10_gram83_run0 : Option (Grid 12) := box27658_10_gram83_run0Rows.map Grid.ofRows
private theorem box27658_10_gram83_run0_eq : (box27658_10_gram82_left.bind (run row27658Orientation.signs 7 0x5341403195407632437132707310)) = box27658_10_gram83_run0 := by decide +kernel

private theorem box27658_10_gram83_run : box27658_10_gram82_left.bind (run row27658Orientation.signs 7 0x5341403195407632437132707310) = box27658_10_gram83_run0 :=
  box27658_10_gram83_run0_eq

private def box27658_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram83_run0 0 0 1 7 (-109305216437153) false).map Grid.toRows)
private def box27658_10_gram83_left : Option (Grid 12) := box27658_10_gram83_leftRows.map Grid.ofRows
private theorem box27658_10_gram83_left_eq : splitChild? row27658Orientation.signs box27658_10_gram83_run0 0 0 1 7 (-109305216437153) false = box27658_10_gram83_left := by decide +kernel

private def box27658_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram83_run0 0 0 1 7 (-109305216437153) true).map Grid.toRows)
private def box27658_10_gram83_right : Option (Grid 12) := box27658_10_gram83_rightRows.map Grid.ofRows
private theorem box27658_10_gram83_right_eq : splitChild? row27658Orientation.signs box27658_10_gram83_run0 0 0 1 7 (-109305216437153) true = box27658_10_gram83_right := by decide +kernel

private def box27658_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram83_left.bind (run row27658Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27658_10_gram84_run0 : Option (Grid 12) := box27658_10_gram84_run0Rows.map Grid.ofRows
private theorem box27658_10_gram84_run0_eq : (box27658_10_gram83_left.bind (run row27658Orientation.signs 1 0x3071)) = box27658_10_gram84_run0 := by decide +kernel

private theorem box27658_10_gram84_run : box27658_10_gram83_left.bind (run row27658Orientation.signs 1 0x3071) = box27658_10_gram84_run0 :=
  box27658_10_gram84_run0_eq

def box27658_10_gram84 : Tree 12 := .close 1 0x3071
private theorem box27658_10_gram84_checked : box27658_10_gram84.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram83_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram84_run (by decide +kernel)

private def box27658_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram83_right.bind (run row27658Orientation.signs 31 0x926565a39253a352a3b9a9b6b6a5b695a265b593954065bab695b5939053954065bab6a5b5936573527390535341504140319540b3849053547143715071))).map Grid.toRows)
private def box27658_10_gram85_run0 : Option (Grid 12) := box27658_10_gram85_run0Rows.map Grid.ofRows
private theorem box27658_10_gram85_run0_eq : (box27658_10_gram83_right.bind (run row27658Orientation.signs 31 0x926565a39253a352a3b9a9b6b6a5b695a265b593954065bab695b5939053954065bab6a5b5936573527390535341504140319540b3849053547143715071)) = box27658_10_gram85_run0 := by decide +kernel

private theorem box27658_10_gram85_run : box27658_10_gram83_right.bind (run row27658Orientation.signs 31 0x926565a39253a352a3b9a9b6b6a5b695a265b593954065bab695b5939053954065bab6a5b5936573527390535341504140319540b3849053547143715071) = box27658_10_gram85_run0 :=
  box27658_10_gram85_run0_eq

def box27658_10_gram85 : Tree 12 := .close 31 0x926565a39253a352a3b9a9b6b6a5b695a265b593954065bab695b5939053954065bab6a5b5936573527390535341504140319540b3849053547143715071
private theorem box27658_10_gram85_checked : box27658_10_gram85.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram83_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram85_run (by decide +kernel)

def box27658_10_gram83 : Tree 12 := .split 7 0x5341403195407632437132707310 1 7 (-109305216437153) box27658_10_gram84 box27658_10_gram85
private theorem box27658_10_gram83_checked : box27658_10_gram83.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram82_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram83_run box27658_10_gram83_left_eq box27658_10_gram83_right_eq box27658_10_gram84_checked box27658_10_gram85_checked

private def box27658_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram82_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_10_gram86_run0 : Option (Grid 12) := box27658_10_gram86_run0Rows.map Grid.ofRows
private theorem box27658_10_gram86_run0_eq : (box27658_10_gram82_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_10_gram86_run0 := by decide +kernel

private theorem box27658_10_gram86_run : box27658_10_gram82_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_10_gram86_run0 :=
  box27658_10_gram86_run0_eq

def box27658_10_gram86 : Tree 12 := .close 1 0x7210
private theorem box27658_10_gram86_checked : box27658_10_gram86.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram82_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram86_run (by decide +kernel)

def box27658_10_gram82 : Tree 12 := .split 3 0x435054715071 0 7 (102383735640850) box27658_10_gram83 box27658_10_gram86
private theorem box27658_10_gram82_checked : box27658_10_gram82.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram81_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram82_run box27658_10_gram82_left_eq box27658_10_gram82_right_eq box27658_10_gram83_checked box27658_10_gram86_checked

private def box27658_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram81_right.bind (run row27658Orientation.signs 3 0x435054715071))).map Grid.toRows)
private def box27658_10_gram87_run0 : Option (Grid 12) := box27658_10_gram87_run0Rows.map Grid.ofRows
private theorem box27658_10_gram87_run0_eq : (box27658_10_gram81_right.bind (run row27658Orientation.signs 3 0x435054715071)) = box27658_10_gram87_run0 := by decide +kernel

private theorem box27658_10_gram87_run : box27658_10_gram81_right.bind (run row27658Orientation.signs 3 0x435054715071) = box27658_10_gram87_run0 :=
  box27658_10_gram87_run0_eq

private def box27658_10_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram87_run0 0 0 0 7 (102383735640850) false).map Grid.toRows)
private def box27658_10_gram87_left : Option (Grid 12) := box27658_10_gram87_leftRows.map Grid.ofRows
private theorem box27658_10_gram87_left_eq : splitChild? row27658Orientation.signs box27658_10_gram87_run0 0 0 0 7 (102383735640850) false = box27658_10_gram87_left := by decide +kernel

private def box27658_10_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram87_run0 0 0 0 7 (102383735640850) true).map Grid.toRows)
private def box27658_10_gram87_right : Option (Grid 12) := box27658_10_gram87_rightRows.map Grid.ofRows
private theorem box27658_10_gram87_right_eq : splitChild? row27658Orientation.signs box27658_10_gram87_run0 0 0 0 7 (102383735640850) true = box27658_10_gram87_right := by decide +kernel

private def box27658_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram87_left.bind (run row27658Orientation.signs 6 0xb0834031b384437132707310))).map Grid.toRows)
private def box27658_10_gram88_run0 : Option (Grid 12) := box27658_10_gram88_run0Rows.map Grid.ofRows
private theorem box27658_10_gram88_run0_eq : (box27658_10_gram87_left.bind (run row27658Orientation.signs 6 0xb0834031b384437132707310)) = box27658_10_gram88_run0 := by decide +kernel

private theorem box27658_10_gram88_run : box27658_10_gram87_left.bind (run row27658Orientation.signs 6 0xb0834031b384437132707310) = box27658_10_gram88_run0 :=
  box27658_10_gram88_run0_eq

private def box27658_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram88_run0 0 0 1 7 (-97985283427433) false).map Grid.toRows)
private def box27658_10_gram88_left : Option (Grid 12) := box27658_10_gram88_leftRows.map Grid.ofRows
private theorem box27658_10_gram88_left_eq : splitChild? row27658Orientation.signs box27658_10_gram88_run0 0 0 1 7 (-97985283427433) false = box27658_10_gram88_left := by decide +kernel

private def box27658_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram88_run0 0 0 1 7 (-97985283427433) true).map Grid.toRows)
private def box27658_10_gram88_right : Option (Grid 12) := box27658_10_gram88_rightRows.map Grid.ofRows
private theorem box27658_10_gram88_right_eq : splitChild? row27658Orientation.signs box27658_10_gram88_run0 0 0 1 7 (-97985283427433) true = box27658_10_gram88_right := by decide +kernel

private def box27658_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram88_left.bind (run row27658Orientation.signs 15 0x65bab59395409053954090535341504140319540b3845471437150717310))).map Grid.toRows)
private def box27658_10_gram89_run0 : Option (Grid 12) := box27658_10_gram89_run0Rows.map Grid.ofRows
private theorem box27658_10_gram89_run0_eq : (box27658_10_gram88_left.bind (run row27658Orientation.signs 15 0x65bab59395409053954090535341504140319540b3845471437150717310)) = box27658_10_gram89_run0 := by decide +kernel

private theorem box27658_10_gram89_run : box27658_10_gram88_left.bind (run row27658Orientation.signs 15 0x65bab59395409053954090535341504140319540b3845471437150717310) = box27658_10_gram89_run0 :=
  box27658_10_gram89_run0_eq

private def box27658_10_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram89_run0 0 0 0 7 (96813877299664) false).map Grid.toRows)
private def box27658_10_gram89_left : Option (Grid 12) := box27658_10_gram89_leftRows.map Grid.ofRows
private theorem box27658_10_gram89_left_eq : splitChild? row27658Orientation.signs box27658_10_gram89_run0 0 0 0 7 (96813877299664) false = box27658_10_gram89_left := by decide +kernel

private def box27658_10_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram89_run0 0 0 0 7 (96813877299664) true).map Grid.toRows)
private def box27658_10_gram89_right : Option (Grid 12) := box27658_10_gram89_rightRows.map Grid.ofRows
private theorem box27658_10_gram89_right_eq : splitChild? row27658Orientation.signs box27658_10_gram89_run0 0 0 0 7 (96813877299664) true = box27658_10_gram89_right := by decide +kernel

private def box27658_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram89_left.bind (run row27658Orientation.signs 13 0xb593b1935341b29092702130b384917450734371327097407310))).map Grid.toRows)
private def box27658_10_gram90_run0 : Option (Grid 12) := box27658_10_gram90_run0Rows.map Grid.ofRows
private theorem box27658_10_gram90_run0_eq : (box27658_10_gram89_left.bind (run row27658Orientation.signs 13 0xb593b1935341b29092702130b384917450734371327097407310)) = box27658_10_gram90_run0 := by decide +kernel

private theorem box27658_10_gram90_run : box27658_10_gram89_left.bind (run row27658Orientation.signs 13 0xb593b1935341b29092702130b384917450734371327097407310) = box27658_10_gram90_run0 :=
  box27658_10_gram90_run0_eq

private def box27658_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram90_run0 0 0 1 7 (-100815266679863) false).map Grid.toRows)
private def box27658_10_gram90_left : Option (Grid 12) := box27658_10_gram90_leftRows.map Grid.ofRows
private theorem box27658_10_gram90_left_eq : splitChild? row27658Orientation.signs box27658_10_gram90_run0 0 0 1 7 (-100815266679863) false = box27658_10_gram90_left := by decide +kernel

private def box27658_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram90_run0 0 0 1 7 (-100815266679863) true).map Grid.toRows)
private def box27658_10_gram90_right : Option (Grid 12) := box27658_10_gram90_rightRows.map Grid.ofRows
private theorem box27658_10_gram90_right_eq : splitChild? row27658Orientation.signs box27658_10_gram90_run0 0 0 1 7 (-100815266679863) true = box27658_10_gram90_right := by decide +kernel

private def box27658_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram90_left.bind (run row27658Orientation.signs 25 0x965395626352954065bab6a5b695b59392539053653253414031954065bab384905354714371527150714071327021707310))).map Grid.toRows)
private def box27658_10_gram91_run0 : Option (Grid 12) := box27658_10_gram91_run0Rows.map Grid.ofRows
private theorem box27658_10_gram91_run0_eq : (box27658_10_gram90_left.bind (run row27658Orientation.signs 25 0x965395626352954065bab6a5b695b59392539053653253414031954065bab384905354714371527150714071327021707310)) = box27658_10_gram91_run0 := by decide +kernel

private theorem box27658_10_gram91_run : box27658_10_gram90_left.bind (run row27658Orientation.signs 25 0x965395626352954065bab6a5b695b59392539053653253414031954065bab384905354714371527150714071327021707310) = box27658_10_gram91_run0 :=
  box27658_10_gram91_run0_eq

def box27658_10_gram91 : Tree 12 := .close 25 0x965395626352954065bab6a5b695b59392539053653253414031954065bab384905354714371527150714071327021707310
private theorem box27658_10_gram91_checked : box27658_10_gram91.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram90_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram91_run (by decide +kernel)

private def box27658_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram90_right.bind (run row27658Orientation.signs 30 0x9562954065bab593925390535341b6219540b296b6a5b284b1849253905365326132b281847154714371827152714271507140714251327021707310))).map Grid.toRows)
private def box27658_10_gram92_run0 : Option (Grid 12) := box27658_10_gram92_run0Rows.map Grid.ofRows
private theorem box27658_10_gram92_run0_eq : (box27658_10_gram90_right.bind (run row27658Orientation.signs 30 0x9562954065bab593925390535341b6219540b296b6a5b284b1849253905365326132b281847154714371827152714271507140714251327021707310)) = box27658_10_gram92_run0 := by decide +kernel

private theorem box27658_10_gram92_run : box27658_10_gram90_right.bind (run row27658Orientation.signs 30 0x9562954065bab593925390535341b6219540b296b6a5b284b1849253905365326132b281847154714371827152714271507140714251327021707310) = box27658_10_gram92_run0 :=
  box27658_10_gram92_run0_eq

def box27658_10_gram92 : Tree 12 := .close 30 0x9562954065bab593925390535341b6219540b296b6a5b284b1849253905365326132b281847154714371827152714271507140714251327021707310
private theorem box27658_10_gram92_checked : box27658_10_gram92.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram90_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram92_run (by decide +kernel)

def box27658_10_gram90 : Tree 12 := .split 13 0xb593b1935341b29092702130b384917450734371327097407310 1 7 (-100815266679863) box27658_10_gram91 box27658_10_gram92
private theorem box27658_10_gram90_checked : box27658_10_gram90.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram89_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram90_run box27658_10_gram90_left_eq box27658_10_gram90_right_eq box27658_10_gram91_checked box27658_10_gram92_checked

private def box27658_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram89_right.bind (run row27658Orientation.signs 31 0x54939563635265bab5a6b6a5b6956395b5936532954065bab6a5b695b5936573527350739053534140319540b38450739053763243715071407132707310))).map Grid.toRows)
private def box27658_10_gram93_run0 : Option (Grid 12) := box27658_10_gram93_run0Rows.map Grid.ofRows
private theorem box27658_10_gram93_run0_eq : (box27658_10_gram89_right.bind (run row27658Orientation.signs 31 0x54939563635265bab5a6b6a5b6956395b5936532954065bab6a5b695b5936573527350739053534140319540b38450739053763243715071407132707310)) = box27658_10_gram93_run0 := by decide +kernel

private theorem box27658_10_gram93_run : box27658_10_gram89_right.bind (run row27658Orientation.signs 31 0x54939563635265bab5a6b6a5b6956395b5936532954065bab6a5b695b5936573527350739053534140319540b38450739053763243715071407132707310) = box27658_10_gram93_run0 :=
  box27658_10_gram93_run0_eq

def box27658_10_gram93 : Tree 12 := .close 31 0x54939563635265bab5a6b6a5b6956395b5936532954065bab6a5b695b5936573527350739053534140319540b38450739053763243715071407132707310
private theorem box27658_10_gram93_checked : box27658_10_gram93.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram89_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram93_run (by decide +kernel)

def box27658_10_gram89 : Tree 12 := .split 15 0x65bab59395409053954090535341504140319540b3845471437150717310 0 7 (96813877299664) box27658_10_gram90 box27658_10_gram93
private theorem box27658_10_gram89_checked : box27658_10_gram89.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram88_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram89_run box27658_10_gram89_left_eq box27658_10_gram89_right_eq box27658_10_gram90_checked box27658_10_gram93_checked

private def box27658_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram88_right.bind (run row27658Orientation.signs 23 0xb184b1939175917497409053954090539540217490535341504142709540b384b084425384715471437150714071))).map Grid.toRows)
private def box27658_10_gram94_run0 : Option (Grid 12) := box27658_10_gram94_run0Rows.map Grid.ofRows
private theorem box27658_10_gram94_run0_eq : (box27658_10_gram88_right.bind (run row27658Orientation.signs 23 0xb184b1939175917497409053954090539540217490535341504142709540b384b084425384715471437150714071)) = box27658_10_gram94_run0 := by decide +kernel

private theorem box27658_10_gram94_run : box27658_10_gram88_right.bind (run row27658Orientation.signs 23 0xb184b1939175917497409053954090539540217490535341504142709540b384b084425384715471437150714071) = box27658_10_gram94_run0 :=
  box27658_10_gram94_run0_eq

private def box27658_10_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram94_run0 0 0 0 7 (96813877299664) false).map Grid.toRows)
private def box27658_10_gram94_left : Option (Grid 12) := box27658_10_gram94_leftRows.map Grid.ofRows
private theorem box27658_10_gram94_left_eq : splitChild? row27658Orientation.signs box27658_10_gram94_run0 0 0 0 7 (96813877299664) false = box27658_10_gram94_left := by decide +kernel

private def box27658_10_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram94_run0 0 0 0 7 (96813877299664) true).map Grid.toRows)
private def box27658_10_gram94_right : Option (Grid 12) := box27658_10_gram94_rightRows.map Grid.ofRows
private theorem box27658_10_gram94_right_eq : splitChild? row27658Orientation.signs box27658_10_gram94_run0 0 0 0 7 (96813877299664) true = box27658_10_gram94_right := by decide +kernel

private def box27658_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram94_left.bind (run row27658Orientation.signs 32 0x9563635265bab5a6b6a5b593b621954065bab296b284b184b5939053653250715341b621847082709540b296b384b2848073507392536132b28143718271527142714071b2909270327021707310))).map Grid.toRows)
private def box27658_10_gram95_run0 : Option (Grid 12) := box27658_10_gram95_run0Rows.map Grid.ofRows
private theorem box27658_10_gram95_run0_eq : (box27658_10_gram94_left.bind (run row27658Orientation.signs 32 0x9563635265bab5a6b6a5b593b621954065bab296b284b184b5939053653250715341b621847082709540b296b384b2848073507392536132b28143718271527142714071b2909270327021707310)) = box27658_10_gram95_run0 := by decide +kernel

private def box27658_10_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram95_run0.bind (run row27658Orientation.signs 7 0x9563635265bab5a6b6a5b593b621))).map Grid.toRows)
private def box27658_10_gram95_run32 : Option (Grid 12) := box27658_10_gram95_run32Rows.map Grid.ofRows
private theorem box27658_10_gram95_run32_eq : (box27658_10_gram95_run0.bind (run row27658Orientation.signs 7 0x9563635265bab5a6b6a5b593b621)) = box27658_10_gram95_run32 := by decide +kernel

private theorem box27658_10_gram95_run : box27658_10_gram94_left.bind (run row27658Orientation.signs 39 0x9563635265bab5a6b6a5b593b621954065bab296b284b184b5939053653250715341b621847082709540b296b384b2848073507392536132b28143718271527142714071b2909270327021707310) = box27658_10_gram95_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x9563635265bab5a6b6a5b593b621954065bab296b284b184b5939053653250715341b621847082709540b296b384b2848073507392536132b28143718271527142714071b2909270327021707310 box27658_10_gram95_run0_eq (box27658_10_gram95_run32_eq)

def box27658_10_gram95 : Tree 12 := .close 39 0x9563635265bab5a6b6a5b593b621954065bab296b284b184b5939053653250715341b621847082709540b296b384b2848073507392536132b28143718271527142714071b2909270327021707310
private theorem box27658_10_gram95_checked : box27658_10_gram95.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram94_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram95_run (by decide +kernel)

private def box27658_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram94_right.bind (run row27658Orientation.signs 15 0xb5939540905395402174507390535341b290927042704371507140717310))).map Grid.toRows)
private def box27658_10_gram96_run0 : Option (Grid 12) := box27658_10_gram96_run0Rows.map Grid.ofRows
private theorem box27658_10_gram96_run0_eq : (box27658_10_gram94_right.bind (run row27658Orientation.signs 15 0xb5939540905395402174507390535341b290927042704371507140717310)) = box27658_10_gram96_run0 := by decide +kernel

private theorem box27658_10_gram96_run : box27658_10_gram94_right.bind (run row27658Orientation.signs 15 0xb5939540905395402174507390535341b290927042704371507140717310) = box27658_10_gram96_run0 :=
  box27658_10_gram96_run0_eq

private def box27658_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram96_run0 0 0 1 7 (-95155300175003) false).map Grid.toRows)
private def box27658_10_gram96_left : Option (Grid 12) := box27658_10_gram96_leftRows.map Grid.ofRows
private theorem box27658_10_gram96_left_eq : splitChild? row27658Orientation.signs box27658_10_gram96_run0 0 0 1 7 (-95155300175003) false = box27658_10_gram96_left := by decide +kernel

private def box27658_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram96_run0 0 0 1 7 (-95155300175003) true).map Grid.toRows)
private def box27658_10_gram96_right : Option (Grid 12) := box27658_10_gram96_rightRows.map Grid.ofRows
private theorem box27658_10_gram96_right_eq : splitChild? row27658Orientation.signs box27658_10_gram96_run0 0 0 1 7 (-95155300175003) true = box27658_10_gram96_right := by decide +kernel

private def box27658_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram96_left.bind (run row27658Orientation.signs 25 0x659395636352954065bab6a5b695b593905365325071534140319540b3845074905354714371527150714071327021707310))).map Grid.toRows)
private def box27658_10_gram97_run0 : Option (Grid 12) := box27658_10_gram97_run0Rows.map Grid.ofRows
private theorem box27658_10_gram97_run0_eq : (box27658_10_gram96_left.bind (run row27658Orientation.signs 25 0x659395636352954065bab6a5b695b593905365325071534140319540b3845074905354714371527150714071327021707310)) = box27658_10_gram97_run0 := by decide +kernel

private theorem box27658_10_gram97_run : box27658_10_gram96_left.bind (run row27658Orientation.signs 25 0x659395636352954065bab6a5b695b593905365325071534140319540b3845074905354714371527150714071327021707310) = box27658_10_gram97_run0 :=
  box27658_10_gram97_run0_eq

def box27658_10_gram97 : Tree 12 := .close 25 0x659395636352954065bab6a5b695b593905365325071534140319540b3845074905354714371527150714071327021707310
private theorem box27658_10_gram97_checked : box27658_10_gram97.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram96_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram97_run (by decide +kernel)

private def box27658_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram96_right.bind (run row27658Orientation.signs 31 0x9562954065bab6a5b593925390535341b6219540b296b6a5b384b284b1849253905365326132b28184715471437182715271427150714071327021707310))).map Grid.toRows)
private def box27658_10_gram98_run0 : Option (Grid 12) := box27658_10_gram98_run0Rows.map Grid.ofRows
private theorem box27658_10_gram98_run0_eq : (box27658_10_gram96_right.bind (run row27658Orientation.signs 31 0x9562954065bab6a5b593925390535341b6219540b296b6a5b384b284b1849253905365326132b28184715471437182715271427150714071327021707310)) = box27658_10_gram98_run0 := by decide +kernel

private theorem box27658_10_gram98_run : box27658_10_gram96_right.bind (run row27658Orientation.signs 31 0x9562954065bab6a5b593925390535341b6219540b296b6a5b384b284b1849253905365326132b28184715471437182715271427150714071327021707310) = box27658_10_gram98_run0 :=
  box27658_10_gram98_run0_eq

def box27658_10_gram98 : Tree 12 := .close 31 0x9562954065bab6a5b593925390535341b6219540b296b6a5b384b284b1849253905365326132b28184715471437182715271427150714071327021707310
private theorem box27658_10_gram98_checked : box27658_10_gram98.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram96_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram98_run (by decide +kernel)

def box27658_10_gram96 : Tree 12 := .split 15 0xb5939540905395402174507390535341b290927042704371507140717310 1 7 (-95155300175003) box27658_10_gram97 box27658_10_gram98
private theorem box27658_10_gram96_checked : box27658_10_gram96.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram94_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram96_run box27658_10_gram96_left_eq box27658_10_gram96_right_eq box27658_10_gram97_checked box27658_10_gram98_checked

def box27658_10_gram94 : Tree 12 := .split 23 0xb184b1939175917497409053954090539540217490535341504142709540b384b084425384715471437150714071 0 7 (96813877299664) box27658_10_gram95 box27658_10_gram96
private theorem box27658_10_gram94_checked : box27658_10_gram94.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram88_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram94_run box27658_10_gram94_left_eq box27658_10_gram94_right_eq box27658_10_gram95_checked box27658_10_gram96_checked

def box27658_10_gram88 : Tree 12 := .split 6 0xb0834031b384437132707310 1 7 (-97985283427433) box27658_10_gram89 box27658_10_gram94
private theorem box27658_10_gram88_checked : box27658_10_gram88.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram87_left = true :=
  Tree.checkToFrom_split_eq box27658_10_gram88_run box27658_10_gram88_left_eq box27658_10_gram88_right_eq box27658_10_gram89_checked box27658_10_gram94_checked

private def box27658_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram87_right.bind (run row27658Orientation.signs 7 0x9540534140314371507132707310))).map Grid.toRows)
private def box27658_10_gram99_run0 : Option (Grid 12) := box27658_10_gram99_run0Rows.map Grid.ofRows
private theorem box27658_10_gram99_run0_eq : (box27658_10_gram87_right.bind (run row27658Orientation.signs 7 0x9540534140314371507132707310)) = box27658_10_gram99_run0 := by decide +kernel

private theorem box27658_10_gram99_run : box27658_10_gram87_right.bind (run row27658Orientation.signs 7 0x9540534140314371507132707310) = box27658_10_gram99_run0 :=
  box27658_10_gram99_run0_eq

private def box27658_10_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram99_run0 0 0 1 7 (-97985283427433) false).map Grid.toRows)
private def box27658_10_gram99_left : Option (Grid 12) := box27658_10_gram99_leftRows.map Grid.ofRows
private theorem box27658_10_gram99_left_eq : splitChild? row27658Orientation.signs box27658_10_gram99_run0 0 0 1 7 (-97985283427433) false = box27658_10_gram99_left := by decide +kernel

private def box27658_10_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram99_run0 0 0 1 7 (-97985283427433) true).map Grid.toRows)
private def box27658_10_gram99_right : Option (Grid 12) := box27658_10_gram99_rightRows.map Grid.ofRows
private theorem box27658_10_gram99_right_eq : splitChild? row27658Orientation.signs box27658_10_gram99_run0 0 0 1 7 (-97985283427433) true = box27658_10_gram99_right := by decide +kernel

private def box27658_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram99_left.bind (run row27658Orientation.signs 24 0x9562954065bab6a5b695b5936573527392539053534140319540b3845273507390537632547143715071407132707310))).map Grid.toRows)
private def box27658_10_gram100_run0 : Option (Grid 12) := box27658_10_gram100_run0Rows.map Grid.ofRows
private theorem box27658_10_gram100_run0_eq : (box27658_10_gram99_left.bind (run row27658Orientation.signs 24 0x9562954065bab6a5b695b5936573527392539053534140319540b3845273507390537632547143715071407132707310)) = box27658_10_gram100_run0 := by decide +kernel

private theorem box27658_10_gram100_run : box27658_10_gram99_left.bind (run row27658Orientation.signs 24 0x9562954065bab6a5b695b5936573527392539053534140319540b3845273507390537632547143715071407132707310) = box27658_10_gram100_run0 :=
  box27658_10_gram100_run0_eq

def box27658_10_gram100 : Tree 12 := .close 24 0x9562954065bab6a5b695b5936573527392539053534140319540b3845273507390537632547143715071407132707310
private theorem box27658_10_gram100_checked : box27658_10_gram100.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram99_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram100_run (by decide +kernel)

private def box27658_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram99_right.bind (run row27658Orientation.signs 27 0x65bab695b593954065bab69565bab695b593905365325031b2909540b0835273925390535341504140319540b3849053547143715071))).map Grid.toRows)
private def box27658_10_gram101_run0 : Option (Grid 12) := box27658_10_gram101_run0Rows.map Grid.ofRows
private theorem box27658_10_gram101_run0_eq : (box27658_10_gram99_right.bind (run row27658Orientation.signs 27 0x65bab695b593954065bab69565bab695b593905365325031b2909540b0835273925390535341504140319540b3849053547143715071)) = box27658_10_gram101_run0 := by decide +kernel

private theorem box27658_10_gram101_run : box27658_10_gram99_right.bind (run row27658Orientation.signs 27 0x65bab695b593954065bab69565bab695b593905365325031b2909540b0835273925390535341504140319540b3849053547143715071) = box27658_10_gram101_run0 :=
  box27658_10_gram101_run0_eq

private def box27658_10_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram101_run0 0 0 0 7 (107953593982036) false).map Grid.toRows)
private def box27658_10_gram101_left : Option (Grid 12) := box27658_10_gram101_leftRows.map Grid.ofRows
private theorem box27658_10_gram101_left_eq : splitChild? row27658Orientation.signs box27658_10_gram101_run0 0 0 0 7 (107953593982036) false = box27658_10_gram101_left := by decide +kernel

private def box27658_10_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram101_run0 0 0 0 7 (107953593982036) true).map Grid.toRows)
private def box27658_10_gram101_right : Option (Grid 12) := box27658_10_gram101_rightRows.map Grid.ofRows
private theorem box27658_10_gram101_right_eq : splitChild? row27658Orientation.signs box27658_10_gram101_run0 0 0 0 7 (107953593982036) true = box27658_10_gram101_right := by decide +kernel

private def box27658_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram101_left.bind (run row27658Orientation.signs 32 0x21bab1a7b287b187a796a296b7a5b2a5a975a175b593b193a763a753a3525341a321a3b9a397a9b6b6a5b695a265a165b384917465735273617321737632437182719270827032702170b74097407310))).map Grid.toRows)
private def box27658_10_gram102_run0 : Option (Grid 12) := box27658_10_gram102_run0Rows.map Grid.ofRows
private theorem box27658_10_gram102_run0_eq : (box27658_10_gram101_left.bind (run row27658Orientation.signs 32 0x21bab1a7b287b187a796a296b7a5b2a5a975a175b593b193a763a753a3525341a321a3b9a397a9b6b6a5b695a265a165b384917465735273617321737632437182719270827032702170b74097407310)) = box27658_10_gram102_run0 := by decide +kernel

private def box27658_10_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram102_run0.bind (run row27658Orientation.signs 8 0x21bab1a7b287b187a796a296b7a5b2a5))).map Grid.toRows)
private def box27658_10_gram102_run32 : Option (Grid 12) := box27658_10_gram102_run32Rows.map Grid.ofRows
private theorem box27658_10_gram102_run32_eq : (box27658_10_gram102_run0.bind (run row27658Orientation.signs 8 0x21bab1a7b287b187a796a296b7a5b2a5)) = box27658_10_gram102_run32 := by decide +kernel

private theorem box27658_10_gram102_run : box27658_10_gram101_left.bind (run row27658Orientation.signs 40 0x21bab1a7b287b187a796a296b7a5b2a5a975a175b593b193a763a753a3525341a321a3b9a397a9b6b6a5b695a265a165b384917465735273617321737632437182719270827032702170b74097407310) = box27658_10_gram102_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x21bab1a7b287b187a796a296b7a5b2a5a975a175b593b193a763a753a3525341a321a3b9a397a9b6b6a5b695a265a165b384917465735273617321737632437182719270827032702170b74097407310 box27658_10_gram102_run0_eq (box27658_10_gram102_run32_eq)

def box27658_10_gram102 : Tree 12 := .close 40 0x21bab1a7b287b187a796a296b7a5b2a5a975a175b593b193a763a753a3525341a321a3b9a397a9b6b6a5b695a265a165b384917465735273617321737632437182719270827032702170b74097407310
private theorem box27658_10_gram102_checked : box27658_10_gram102.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram101_left = true :=
  Tree.checkToFrom_close_eq box27658_10_gram102_run (by decide +kernel)

private def box27658_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram101_right.bind (run row27658Orientation.signs 18 0x21b8b176b6a5b2a5a265b193657352739173617376328271b79082703270217097407310))).map Grid.toRows)
private def box27658_10_gram103_run0 : Option (Grid 12) := box27658_10_gram103_run0Rows.map Grid.ofRows
private theorem box27658_10_gram103_run0_eq : (box27658_10_gram101_right.bind (run row27658Orientation.signs 18 0x21b8b176b6a5b2a5a265b193657352739173617376328271b79082703270217097407310)) = box27658_10_gram103_run0 := by decide +kernel

private theorem box27658_10_gram103_run : box27658_10_gram101_right.bind (run row27658Orientation.signs 18 0x21b8b176b6a5b2a5a265b193657352739173617376328271b79082703270217097407310) = box27658_10_gram103_run0 :=
  box27658_10_gram103_run0_eq

def box27658_10_gram103 : Tree 12 := .close 18 0x21b8b176b6a5b2a5a265b193657352739173617376328271b79082703270217097407310
private theorem box27658_10_gram103_checked : box27658_10_gram103.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram101_right = true :=
  Tree.checkToFrom_close_eq box27658_10_gram103_run (by decide +kernel)

def box27658_10_gram101 : Tree 12 := .split 27 0x65bab695b593954065bab69565bab695b593905365325031b2909540b0835273925390535341504140319540b3849053547143715071 0 7 (107953593982036) box27658_10_gram102 box27658_10_gram103
private theorem box27658_10_gram101_checked : box27658_10_gram101.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram99_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram101_run box27658_10_gram101_left_eq box27658_10_gram101_right_eq box27658_10_gram102_checked box27658_10_gram103_checked

def box27658_10_gram99 : Tree 12 := .split 7 0x9540534140314371507132707310 1 7 (-97985283427433) box27658_10_gram100 box27658_10_gram101
private theorem box27658_10_gram99_checked : box27658_10_gram99.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram87_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram99_run box27658_10_gram99_left_eq box27658_10_gram99_right_eq box27658_10_gram100_checked box27658_10_gram101_checked

def box27658_10_gram87 : Tree 12 := .split 3 0x435054715071 0 7 (102383735640850) box27658_10_gram88 box27658_10_gram99
private theorem box27658_10_gram87_checked : box27658_10_gram87.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram81_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram87_run box27658_10_gram87_left_eq box27658_10_gram87_right_eq box27658_10_gram88_checked box27658_10_gram99_checked

def box27658_10_gram81 : Tree 12 := .split 1 0x8071 1 7 (-103645249932293) box27658_10_gram82 box27658_10_gram87
theorem box27658_10_gram81_checked : box27658_10_gram81.checkToFrom row27658Orientation.signs (fun _ => false) box27658_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box27658_10_gram81_run box27658_10_gram81_left_eq box27658_10_gram81_right_eq box27658_10_gram82_checked box27658_10_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
