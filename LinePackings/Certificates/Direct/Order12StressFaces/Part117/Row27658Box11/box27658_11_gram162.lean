module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

/-! # Gram checks for row 27658 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_11_gram162_run : box27658_11_gram161_left.bind (run row27658Orientation.signs 0 0x0) = box27658_11_gram161_left :=
  run_from_zero row27658Orientation.signs 0 box27658_11_gram161_left

private def box27658_11_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram161_left 0 0 1 7 (-79306309678434) false).map Grid.toRows)
private def box27658_11_gram162_left : Option (Grid 12) := box27658_11_gram162_leftRows.map Grid.ofRows
private theorem box27658_11_gram162_left_eq : splitChild? row27658Orientation.signs box27658_11_gram161_left 0 0 1 7 (-79306309678434) false = box27658_11_gram162_left := by decide +kernel

private def box27658_11_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram161_left 0 0 1 7 (-79306309678434) true).map Grid.toRows)
private def box27658_11_gram162_right : Option (Grid 12) := box27658_11_gram162_rightRows.map Grid.ofRows
private theorem box27658_11_gram162_right_eq : splitChild? row27658Orientation.signs box27658_11_gram161_left 0 0 1 7 (-79306309678434) true = box27658_11_gram162_right := by decide +kernel

private def box27658_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram162_left.bind (run row27658Orientation.signs 8 0x97535341403195405471437150717310))).map Grid.toRows)
private def box27658_11_gram163_run0 : Option (Grid 12) := box27658_11_gram163_run0Rows.map Grid.ofRows
private theorem box27658_11_gram163_run0_eq : (box27658_11_gram162_left.bind (run row27658Orientation.signs 8 0x97535341403195405471437150717310)) = box27658_11_gram163_run0 := by decide +kernel

private theorem box27658_11_gram163_run : box27658_11_gram162_left.bind (run row27658Orientation.signs 8 0x97535341403195405471437150717310) = box27658_11_gram163_run0 :=
  box27658_11_gram163_run0_eq

private def box27658_11_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram163_run0 0 0 0 7 (119075668282319) false).map Grid.toRows)
private def box27658_11_gram163_left : Option (Grid 12) := box27658_11_gram163_leftRows.map Grid.ofRows
private theorem box27658_11_gram163_left_eq : splitChild? row27658Orientation.signs box27658_11_gram163_run0 0 0 0 7 (119075668282319) false = box27658_11_gram163_left := by decide +kernel

private def box27658_11_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram163_run0 0 0 0 7 (119075668282319) true).map Grid.toRows)
private def box27658_11_gram163_right : Option (Grid 12) := box27658_11_gram163_rightRows.map Grid.ofRows
private theorem box27658_11_gram163_right_eq : splitChild? row27658Orientation.signs box27658_11_gram163_run0 0 0 0 7 (119075668282319) true = box27658_11_gram163_right := by decide +kernel

private def box27658_11_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram163_left.bind (run row27658Orientation.signs 3 0x954090537310))).map Grid.toRows)
private def box27658_11_gram164_run0 : Option (Grid 12) := box27658_11_gram164_run0Rows.map Grid.ofRows
private theorem box27658_11_gram164_run0_eq : (box27658_11_gram163_left.bind (run row27658Orientation.signs 3 0x954090537310)) = box27658_11_gram164_run0 := by decide +kernel

private theorem box27658_11_gram164_run : box27658_11_gram163_left.bind (run row27658Orientation.signs 3 0x954090537310) = box27658_11_gram164_run0 :=
  box27658_11_gram164_run0_eq

private def box27658_11_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram164_run0 0 0 1 7 (-83822341032965) false).map Grid.toRows)
private def box27658_11_gram164_left : Option (Grid 12) := box27658_11_gram164_leftRows.map Grid.ofRows
private theorem box27658_11_gram164_left_eq : splitChild? row27658Orientation.signs box27658_11_gram164_run0 0 0 1 7 (-83822341032965) false = box27658_11_gram164_left := by decide +kernel

private def box27658_11_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram164_run0 0 0 1 7 (-83822341032965) true).map Grid.toRows)
private def box27658_11_gram164_right : Option (Grid 12) := box27658_11_gram164_rightRows.map Grid.ofRows
private theorem box27658_11_gram164_right_eq : splitChild? row27658Orientation.signs box27658_11_gram164_run0 0 0 1 7 (-83822341032965) true = box27658_11_gram164_right := by decide +kernel

private def box27658_11_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram164_left.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a56175a2652174b593b193617365324270b7409540914065bab695b593b283b083657352739053534150414231403182709540b38490539143763254714371807150714071327021707310))).map Grid.toRows)
private def box27658_11_gram165_run0 : Option (Grid 12) := box27658_11_gram165_run0Rows.map Grid.ofRows
private theorem box27658_11_gram165_run0_eq : (box27658_11_gram164_left.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a56175a2652174b593b193617365324270b7409540914065bab695b593b283b083657352739053534150414231403182709540b38490539143763254714371807150714071327021707310)) = box27658_11_gram165_run0 := by decide +kernel

private def box27658_11_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram165_run0.bind (run row27658Orientation.signs 9 0x21b8b176b6a5b2a56175a2652174b593b193))).map Grid.toRows)
private def box27658_11_gram165_run32 : Option (Grid 12) := box27658_11_gram165_run32Rows.map Grid.ofRows
private theorem box27658_11_gram165_run32_eq : (box27658_11_gram165_run0.bind (run row27658Orientation.signs 9 0x21b8b176b6a5b2a56175a2652174b593b193)) = box27658_11_gram165_run32 := by decide +kernel

private theorem box27658_11_gram165_run : box27658_11_gram164_left.bind (run row27658Orientation.signs 41 0x21b8b176b6a5b2a56175a2652174b593b193617365324270b7409540914065bab695b593b283b083657352739053534150414231403182709540b38490539143763254714371807150714071327021707310) = box27658_11_gram165_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x21b8b176b6a5b2a56175a2652174b593b193617365324270b7409540914065bab695b593b283b083657352739053534150414231403182709540b38490539143763254714371807150714071327021707310 box27658_11_gram165_run0_eq (box27658_11_gram165_run32_eq)

def box27658_11_gram165 : Tree 12 := .close 41 0x21b8b176b6a5b2a56175a2652174b593b193617365324270b7409540914065bab695b593b283b083657352739053534150414231403182709540b38490539143763254714371807150714071327021707310
private theorem box27658_11_gram165_checked : box27658_11_gram165.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram164_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram165_run (by decide +kernel)

private def box27658_11_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram164_right.bind (run row27658Orientation.signs 20 0x9540b593b19390539540917450319740b0839053534140319540b384b18490538471547143715071))).map Grid.toRows)
private def box27658_11_gram166_run0 : Option (Grid 12) := box27658_11_gram166_run0Rows.map Grid.ofRows
private theorem box27658_11_gram166_run0_eq : (box27658_11_gram164_right.bind (run row27658Orientation.signs 20 0x9540b593b19390539540917450319740b0839053534140319540b384b18490538471547143715071)) = box27658_11_gram166_run0 := by decide +kernel

private theorem box27658_11_gram166_run : box27658_11_gram164_right.bind (run row27658Orientation.signs 20 0x9540b593b19390539540917450319740b0839053534140319540b384b18490538471547143715071) = box27658_11_gram166_run0 :=
  box27658_11_gram166_run0_eq

private def box27658_11_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram166_run0 0 0 0 7 (116349885687440) false).map Grid.toRows)
private def box27658_11_gram166_left : Option (Grid 12) := box27658_11_gram166_leftRows.map Grid.ofRows
private theorem box27658_11_gram166_left_eq : splitChild? row27658Orientation.signs box27658_11_gram166_run0 0 0 0 7 (116349885687440) false = box27658_11_gram166_left := by decide +kernel

private def box27658_11_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram166_run0 0 0 0 7 (116349885687440) true).map Grid.toRows)
private def box27658_11_gram166_right : Option (Grid 12) := box27658_11_gram166_rightRows.map Grid.ofRows
private theorem box27658_11_gram166_right_eq : splitChild? row27658Orientation.signs box27658_11_gram166_run0 0 0 0 7 (116349885687440) true = box27658_11_gram166_right := by decide +kernel

private def box27658_11_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram166_left.bind (run row27658Orientation.signs 32 0xb1626152b132b28165bab5a6b176b6a5b2a5b695a265b593b193615265326132827152715341b2909270217095409140213065bab38491745074b6737632b78143714071b790327097407310))).map Grid.toRows)
private def box27658_11_gram167_run0 : Option (Grid 12) := box27658_11_gram167_run0Rows.map Grid.ofRows
private theorem box27658_11_gram167_run0_eq : (box27658_11_gram166_left.bind (run row27658Orientation.signs 32 0xb1626152b132b28165bab5a6b176b6a5b2a5b695a265b593b193615265326132827152715341b2909270217095409140213065bab38491745074b6737632b78143714071b790327097407310)) = box27658_11_gram167_run0 := by decide +kernel

private def box27658_11_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram167_run0.bind (run row27658Orientation.signs 6 0xb1626152b132b28165bab5a6))).map Grid.toRows)
private def box27658_11_gram167_run32 : Option (Grid 12) := box27658_11_gram167_run32Rows.map Grid.ofRows
private theorem box27658_11_gram167_run32_eq : (box27658_11_gram167_run0.bind (run row27658Orientation.signs 6 0xb1626152b132b28165bab5a6)) = box27658_11_gram167_run32 := by decide +kernel

private theorem box27658_11_gram167_run : box27658_11_gram166_left.bind (run row27658Orientation.signs 38 0xb1626152b132b28165bab5a6b176b6a5b2a5b695a265b593b193615265326132827152715341b2909270217095409140213065bab38491745074b6737632b78143714071b790327097407310) = box27658_11_gram167_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0xb1626152b132b28165bab5a6b176b6a5b2a5b695a265b593b193615265326132827152715341b2909270217095409140213065bab38491745074b6737632b78143714071b790327097407310 box27658_11_gram167_run0_eq (box27658_11_gram167_run32_eq)

def box27658_11_gram167 : Tree 12 := .close 38 0xb1626152b132b28165bab5a6b176b6a5b2a5b695a265b593b193615265326132827152715341b2909270217095409140213065bab38491745074b6737632b78143714071b790327097407310
private theorem box27658_11_gram167_checked : box27658_11_gram167.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram166_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram167_run (by decide +kernel)

private def box27658_11_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram166_right.bind (run row27658Orientation.signs 32 0x65a3a3b2b372a3526352b781b281b261a32165bab5a6b176b6a5b695a3956175a265a1652174b593b193615265324270954065baa9b6b296b6a5b69591742174b5935273925390536532613253414031827042709740954065bab384b673527361739053a1527632b78143718271807150714071423132702170b7407310))).map Grid.toRows)
private def box27658_11_gram168_run0 : Option (Grid 12) := box27658_11_gram168_run0Rows.map Grid.ofRows
private theorem box27658_11_gram168_run0_eq : (box27658_11_gram166_right.bind (run row27658Orientation.signs 32 0x65a3a3b2b372a3526352b781b281b261a32165bab5a6b176b6a5b695a3956175a265a1652174b593b193615265324270954065baa9b6b296b6a5b69591742174b5935273925390536532613253414031827042709740954065bab384b673527361739053a1527632b78143718271807150714071423132702170b7407310)) = box27658_11_gram168_run0 := by decide +kernel

private def box27658_11_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram168_run0.bind (run row27658Orientation.signs 31 0x65a3a3b2b372a3526352b781b281b261a32165bab5a6b176b6a5b695a3956175a265a1652174b593b193615265324270954065baa9b6b296b6a5b6959174))).map Grid.toRows)
private def box27658_11_gram168_run32 : Option (Grid 12) := box27658_11_gram168_run32Rows.map Grid.ofRows
private theorem box27658_11_gram168_run32_eq : (box27658_11_gram168_run0.bind (run row27658Orientation.signs 31 0x65a3a3b2b372a3526352b781b281b261a32165bab5a6b176b6a5b695a3956175a265a1652174b593b193615265324270954065baa9b6b296b6a5b6959174)) = box27658_11_gram168_run32 := by decide +kernel

private theorem box27658_11_gram168_run : box27658_11_gram166_right.bind (run row27658Orientation.signs 63 0x65a3a3b2b372a3526352b781b281b261a32165bab5a6b176b6a5b695a3956175a265a1652174b593b193615265324270954065baa9b6b296b6a5b69591742174b5935273925390536532613253414031827042709740954065bab384b673527361739053a1527632b78143718271807150714071423132702170b7407310) = box27658_11_gram168_run32 :=
  run_from_eq row27658Orientation.signs 32 31 0x65a3a3b2b372a3526352b781b281b261a32165bab5a6b176b6a5b695a3956175a265a1652174b593b193615265324270954065baa9b6b296b6a5b69591742174b5935273925390536532613253414031827042709740954065bab384b673527361739053a1527632b78143718271807150714071423132702170b7407310 box27658_11_gram168_run0_eq (box27658_11_gram168_run32_eq)

def box27658_11_gram168 : Tree 12 := .close 63 0x65a3a3b2b372a3526352b781b281b261a32165bab5a6b176b6a5b695a3956175a265a1652174b593b193615265324270954065baa9b6b296b6a5b69591742174b5935273925390536532613253414031827042709740954065bab384b673527361739053a1527632b78143718271807150714071423132702170b7407310
private theorem box27658_11_gram168_checked : box27658_11_gram168.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram166_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram168_run (by decide +kernel)

def box27658_11_gram166 : Tree 12 := .split 20 0x9540b593b19390539540917450319740b0839053534140319540b384b18490538471547143715071 0 7 (116349885687440) box27658_11_gram167 box27658_11_gram168
private theorem box27658_11_gram166_checked : box27658_11_gram166.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram164_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram166_run box27658_11_gram166_left_eq box27658_11_gram166_right_eq box27658_11_gram167_checked box27658_11_gram168_checked

def box27658_11_gram164 : Tree 12 := .split 3 0x954090537310 1 7 (-83822341032965) box27658_11_gram165 box27658_11_gram166
private theorem box27658_11_gram164_checked : box27658_11_gram164.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram163_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram164_run box27658_11_gram164_left_eq box27658_11_gram164_right_eq box27658_11_gram165_checked box27658_11_gram166_checked

private def box27658_11_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram163_right.bind (run row27658Orientation.signs 32 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9a296b2a5b193a95092539053a052a26591749740954065bab593b6739053b781b19365325031b740954091409174b283b0835273905353414031827097409540b38490537632437180715071327021707310))).map Grid.toRows)
private def box27658_11_gram169_run0 : Option (Grid 12) := box27658_11_gram169_run0Rows.map Grid.ofRows
private theorem box27658_11_gram169_run0_eq : (box27658_11_gram163_right.bind (run row27658Orientation.signs 32 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9a296b2a5b193a95092539053a052a26591749740954065bab593b6739053b781b19365325031b740954091409174b283b0835273905353414031827097409540b38490537632437180715071327021707310)) = box27658_11_gram169_run0 := by decide +kernel

private def box27658_11_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram169_run0.bind (run row27658Orientation.signs 22 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9a296b2a5b193a95092539053a052a2659174))).map Grid.toRows)
private def box27658_11_gram169_run32 : Option (Grid 12) := box27658_11_gram169_run32Rows.map Grid.ofRows
private theorem box27658_11_gram169_run32_eq : (box27658_11_gram169_run0.bind (run row27658Orientation.signs 22 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9a296b2a5b193a95092539053a052a2659174)) = box27658_11_gram169_run32 := by decide +kernel

private theorem box27658_11_gram169_run : box27658_11_gram163_right.bind (run row27658Orientation.signs 54 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9a296b2a5b193a95092539053a052a26591749740954065bab593b6739053b781b19365325031b740954091409174b283b0835273905353414031827097409540b38490537632437180715071327021707310) = box27658_11_gram169_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9a296b2a5b193a95092539053a052a26591749740954065bab593b6739053b781b19365325031b740954091409174b283b0835273905353414031827097409540b38490537632437180715071327021707310 box27658_11_gram169_run0_eq (box27658_11_gram169_run32_eq)

def box27658_11_gram169 : Tree 12 := .close 54 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9a296b2a5b193a95092539053a052a26591749740954065bab593b6739053b781b19365325031b740954091409174b283b0835273905353414031827097409540b38490537632437180715071327021707310
private theorem box27658_11_gram169_checked : box27658_11_gram169.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram163_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram169_run (by decide +kernel)

def box27658_11_gram163 : Tree 12 := .split 8 0x97535341403195405471437150717310 0 7 (119075668282319) box27658_11_gram164 box27658_11_gram169
private theorem box27658_11_gram163_checked : box27658_11_gram163.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram162_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram163_run box27658_11_gram163_left_eq box27658_11_gram163_right_eq box27658_11_gram164_checked box27658_11_gram169_checked

private def box27658_11_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram162_right.bind (run row27658Orientation.signs 22 0xb384917490535341435097409540905353414031435095409753905385415341403143509540547143715071))).map Grid.toRows)
private def box27658_11_gram170_run0 : Option (Grid 12) := box27658_11_gram170_run0Rows.map Grid.ofRows
private theorem box27658_11_gram170_run0_eq : (box27658_11_gram162_right.bind (run row27658Orientation.signs 22 0xb384917490535341435097409540905353414031435095409753905385415341403143509540547143715071)) = box27658_11_gram170_run0 := by decide +kernel

private theorem box27658_11_gram170_run : box27658_11_gram162_right.bind (run row27658Orientation.signs 22 0xb384917490535341435097409540905353414031435095409753905385415341403143509540547143715071) = box27658_11_gram170_run0 :=
  box27658_11_gram170_run0_eq

private def box27658_11_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram170_run0 0 0 0 7 (119075668282319) false).map Grid.toRows)
private def box27658_11_gram170_left : Option (Grid 12) := box27658_11_gram170_leftRows.map Grid.ofRows
private theorem box27658_11_gram170_left_eq : splitChild? row27658Orientation.signs box27658_11_gram170_run0 0 0 0 7 (119075668282319) false = box27658_11_gram170_left := by decide +kernel

private def box27658_11_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram170_run0 0 0 0 7 (119075668282319) true).map Grid.toRows)
private def box27658_11_gram170_right : Option (Grid 12) := box27658_11_gram170_rightRows.map Grid.ofRows
private theorem box27658_11_gram170_right_eq : splitChild? row27658Orientation.signs box27658_11_gram170_run0 0 0 0 7 (119075668282319) true = box27658_11_gram170_right := by decide +kernel

private def box27658_11_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram170_left.bind (run row27658Orientation.signs 31 0x95409053b7819540b184b19390539174b74097409540b0845074b28182714071534142314031b29021702130b193b0839173807343719270327097407310))).map Grid.toRows)
private def box27658_11_gram171_run0 : Option (Grid 12) := box27658_11_gram171_run0Rows.map Grid.ofRows
private theorem box27658_11_gram171_run0_eq : (box27658_11_gram170_left.bind (run row27658Orientation.signs 31 0x95409053b7819540b184b19390539174b74097409540b0845074b28182714071534142314031b29021702130b193b0839173807343719270327097407310)) = box27658_11_gram171_run0 := by decide +kernel

private theorem box27658_11_gram171_run : box27658_11_gram170_left.bind (run row27658Orientation.signs 31 0x95409053b7819540b184b19390539174b74097409540b0845074b28182714071534142314031b29021702130b193b0839173807343719270327097407310) = box27658_11_gram171_run0 :=
  box27658_11_gram171_run0_eq

private def box27658_11_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram171_run0 0 0 1 7 (-74790278323903) false).map Grid.toRows)
private def box27658_11_gram171_left : Option (Grid 12) := box27658_11_gram171_leftRows.map Grid.ofRows
private theorem box27658_11_gram171_left_eq : splitChild? row27658Orientation.signs box27658_11_gram171_run0 0 0 1 7 (-74790278323903) false = box27658_11_gram171_left := by decide +kernel

private def box27658_11_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram171_run0 0 0 1 7 (-74790278323903) true).map Grid.toRows)
private def box27658_11_gram171_right : Option (Grid 12) := box27658_11_gram171_rightRows.map Grid.ofRows
private theorem box27658_11_gram171_right_eq : splitChild? row27658Orientation.signs box27658_11_gram171_run0 0 0 1 7 (-74790278323903) true = box27658_11_gram171_right := by decide +kernel

private def box27658_11_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram171_left.bind (run row27658Orientation.signs 32 0x21b6b176b6a56175b593b193b6839562b352635265ba86b9b5a6b296b6a592659174b593b6218621b321927098409740954065ba86b9b296b593b193925390536152b621b32198709270954065ba6197b2969174b593b19392539053b6219270974095406197b2969174b19392539053b621974095406197b296b28491749253905365325341b621427097409540b296b384b284b1845074b673807392539053763261328471547153714371827152714271807150714071327021707310))).map Grid.toRows)
private def box27658_11_gram172_run0 : Option (Grid 12) := box27658_11_gram172_run0Rows.map Grid.ofRows
private theorem box27658_11_gram172_run0_eq : (box27658_11_gram171_left.bind (run row27658Orientation.signs 32 0x21b6b176b6a56175b593b193b6839562b352635265ba86b9b5a6b296b6a592659174b593b6218621b321927098409740954065ba86b9b296b593b193925390536152b621b32198709270954065ba6197b2969174b593b19392539053b6219270974095406197b2969174b19392539053b621974095406197b296b28491749253905365325341b621427097409540b296b384b284b1845074b673807392539053763261328471547153714371827152714271807150714071327021707310)) = box27658_11_gram172_run0 := by decide +kernel

private def box27658_11_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram172_run0.bind (run row27658Orientation.signs 32 0x21b6b176b6a56175b593b193b6839562b352635265ba86b9b5a6b296b6a592659174b593b6218621b321927098409740954065ba86b9b296b593b193925390536152b621b32198709270954065ba6197b2969174b593b19392539053b6219270974095406197b2969174b19392539053b621974095406197b296b2849174))).map Grid.toRows)
private def box27658_11_gram172_run32 : Option (Grid 12) := box27658_11_gram172_run32Rows.map Grid.ofRows
private theorem box27658_11_gram172_run32_eq : (box27658_11_gram172_run0.bind (run row27658Orientation.signs 32 0x21b6b176b6a56175b593b193b6839562b352635265ba86b9b5a6b296b6a592659174b593b6218621b321927098409740954065ba86b9b296b593b193925390536152b621b32198709270954065ba6197b2969174b593b19392539053b6219270974095406197b2969174b19392539053b621974095406197b296b2849174)) = box27658_11_gram172_run32 := by decide +kernel

private def box27658_11_gram172_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram172_run32.bind (run row27658Orientation.signs 31 0x21b6b176b6a56175b593b193b6839562b352635265ba86b9b5a6b296b6a592659174b593b6218621b321927098409740954065ba86b9b296b593b1939253))).map Grid.toRows)
private def box27658_11_gram172_run64 : Option (Grid 12) := box27658_11_gram172_run64Rows.map Grid.ofRows
private theorem box27658_11_gram172_run64_eq : (box27658_11_gram172_run32.bind (run row27658Orientation.signs 31 0x21b6b176b6a56175b593b193b6839562b352635265ba86b9b5a6b296b6a592659174b593b6218621b321927098409740954065ba86b9b296b593b1939253)) = box27658_11_gram172_run64 := by decide +kernel

private theorem box27658_11_gram172_run : box27658_11_gram171_left.bind (run row27658Orientation.signs 95 0x21b6b176b6a56175b593b193b6839562b352635265ba86b9b5a6b296b6a592659174b593b6218621b321927098409740954065ba86b9b296b593b193925390536152b621b32198709270954065ba6197b2969174b593b19392539053b6219270974095406197b2969174b19392539053b621974095406197b296b28491749253905365325341b621427097409540b296b384b284b1845074b673807392539053763261328471547153714371827152714271807150714071327021707310) = box27658_11_gram172_run64 :=
  run_from_eq row27658Orientation.signs 32 63 0x21b6b176b6a56175b593b193b6839562b352635265ba86b9b5a6b296b6a592659174b593b6218621b321927098409740954065ba86b9b296b593b193925390536152b621b32198709270954065ba6197b2969174b593b19392539053b6219270974095406197b2969174b19392539053b621974095406197b296b28491749253905365325341b621427097409540b296b384b284b1845074b673807392539053763261328471547153714371827152714271807150714071327021707310 box27658_11_gram172_run0_eq (run_from_eq row27658Orientation.signs 32 31 0x21b6b176b6a56175b593b193b6839562b352635265ba86b9b5a6b296b6a592659174b593b6218621b321927098409740954065ba86b9b296b593b193925390536152b621b32198709270954065ba6197b2969174b593b19392539053b6219270974095406197b2969174b19392539053b621974095406197b296b2849174 box27658_11_gram172_run32_eq (box27658_11_gram172_run64_eq))

def box27658_11_gram172 : Tree 12 := .close 95 0x21b6b176b6a56175b593b193b6839562b352635265ba86b9b5a6b296b6a592659174b593b6218621b321927098409740954065ba86b9b296b593b193925390536152b621b32198709270954065ba6197b2969174b593b19392539053b6219270974095406197b2969174b19392539053b621974095406197b296b28491749253905365325341b621427097409540b296b384b284b1845074b673807392539053763261328471547153714371827152714271807150714071327021707310
private theorem box27658_11_gram172_checked : box27658_11_gram172.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram171_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram172_run (by decide +kernel)

private def box27658_11_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram171_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a59265b5939253615265325341b621b3214350b740954065bab296b284b184b08492539053847150715341b621b54095408130b296b284b184b0845074b67381738073925376326132b781847154715371437182715271427150714071327021707310))).map Grid.toRows)
private def box27658_11_gram173_run0 : Option (Grid 12) := box27658_11_gram173_run0Rows.map Grid.ofRows
private theorem box27658_11_gram173_run0_eq : (box27658_11_gram171_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a59265b5939253615265325341b621b3214350b740954065bab296b284b184b08492539053847150715341b621b54095408130b296b284b184b0845074b67381738073925376326132b781847154715371437182715271427150714071327021707310)) = box27658_11_gram173_run0 := by decide +kernel

private def box27658_11_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram173_run0.bind (run row27658Orientation.signs 21 0x21b8b296b176b6a59265b5939253615265325341b621b3214350b740954065bab296b284b184b0849253))).map Grid.toRows)
private def box27658_11_gram173_run32 : Option (Grid 12) := box27658_11_gram173_run32Rows.map Grid.ofRows
private theorem box27658_11_gram173_run32_eq : (box27658_11_gram173_run0.bind (run row27658Orientation.signs 21 0x21b8b296b176b6a59265b5939253615265325341b621b3214350b740954065bab296b284b184b0849253)) = box27658_11_gram173_run32 := by decide +kernel

private theorem box27658_11_gram173_run : box27658_11_gram171_right.bind (run row27658Orientation.signs 53 0x21b8b296b176b6a59265b5939253615265325341b621b3214350b740954065bab296b284b184b08492539053847150715341b621b54095408130b296b284b184b0845074b67381738073925376326132b781847154715371437182715271427150714071327021707310) = box27658_11_gram173_run32 :=
  run_from_eq row27658Orientation.signs 32 21 0x21b8b296b176b6a59265b5939253615265325341b621b3214350b740954065bab296b284b184b08492539053847150715341b621b54095408130b296b284b184b0845074b67381738073925376326132b781847154715371437182715271427150714071327021707310 box27658_11_gram173_run0_eq (box27658_11_gram173_run32_eq)

def box27658_11_gram173 : Tree 12 := .close 53 0x21b8b296b176b6a59265b5939253615265325341b621b3214350b740954065bab296b284b184b08492539053847150715341b621b54095408130b296b284b184b0845074b67381738073925376326132b781847154715371437182715271427150714071327021707310
private theorem box27658_11_gram173_checked : box27658_11_gram173.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram171_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram173_run (by decide +kernel)

def box27658_11_gram171 : Tree 12 := .split 31 0x95409053b7819540b184b19390539174b74097409540b0845074b28182714071534142314031b29021702130b193b0839173807343719270327097407310 1 7 (-74790278323903) box27658_11_gram172 box27658_11_gram173
private theorem box27658_11_gram171_checked : box27658_11_gram171.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram170_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram171_run box27658_11_gram171_left_eq box27658_11_gram171_right_eq box27658_11_gram172_checked box27658_11_gram173_checked

private def box27658_11_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram170_right.bind (run row27658Orientation.signs 10 0x5341403195409053867276324371507132707310))).map Grid.toRows)
private def box27658_11_gram174_run0 : Option (Grid 12) := box27658_11_gram174_run0Rows.map Grid.ofRows
private theorem box27658_11_gram174_run0_eq : (box27658_11_gram170_right.bind (run row27658Orientation.signs 10 0x5341403195409053867276324371507132707310)) = box27658_11_gram174_run0 := by decide +kernel

private theorem box27658_11_gram174_run : box27658_11_gram170_right.bind (run row27658Orientation.signs 10 0x5341403195409053867276324371507132707310) = box27658_11_gram174_run0 :=
  box27658_11_gram174_run0_eq

private def box27658_11_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram174_run0 0 0 1 7 (-74790278323903) false).map Grid.toRows)
private def box27658_11_gram174_left : Option (Grid 12) := box27658_11_gram174_leftRows.map Grid.ofRows
private theorem box27658_11_gram174_left_eq : splitChild? row27658Orientation.signs box27658_11_gram174_run0 0 0 1 7 (-74790278323903) false = box27658_11_gram174_left := by decide +kernel

private def box27658_11_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram174_run0 0 0 1 7 (-74790278323903) true).map Grid.toRows)
private def box27658_11_gram174_right : Option (Grid 12) := box27658_11_gram174_rightRows.map Grid.ofRows
private theorem box27658_11_gram174_right_eq : splitChild? row27658Orientation.signs box27658_11_gram174_run0 0 0 1 7 (-74790278323903) true = box27658_11_gram174_right := by decide +kernel

private def box27658_11_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram174_left.bind (run row27658Orientation.signs 22 0xb781b193b740954091409174b08390535341403197409540b384b18490538571847154714371807150717310))).map Grid.toRows)
private def box27658_11_gram175_run0 : Option (Grid 12) := box27658_11_gram175_run0Rows.map Grid.ofRows
private theorem box27658_11_gram175_run0_eq : (box27658_11_gram174_left.bind (run row27658Orientation.signs 22 0xb781b193b740954091409174b08390535341403197409540b384b18490538571847154714371807150717310)) = box27658_11_gram175_run0 := by decide +kernel

private theorem box27658_11_gram175_run : box27658_11_gram174_left.bind (run row27658Orientation.signs 22 0xb781b193b740954091409174b08390535341403197409540b384b18490538571847154714371807150717310) = box27658_11_gram175_run0 :=
  box27658_11_gram175_run0_eq

private def box27658_11_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram175_run0 0 0 0 7 (121801450877197) false).map Grid.toRows)
private def box27658_11_gram175_left : Option (Grid 12) := box27658_11_gram175_leftRows.map Grid.ofRows
private theorem box27658_11_gram175_left_eq : splitChild? row27658Orientation.signs box27658_11_gram175_run0 0 0 0 7 (121801450877197) false = box27658_11_gram175_left := by decide +kernel

private def box27658_11_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram175_run0 0 0 0 7 (121801450877197) true).map Grid.toRows)
private def box27658_11_gram175_right : Option (Grid 12) := box27658_11_gram175_rightRows.map Grid.ofRows
private theorem box27658_11_gram175_right_eq : splitChild? row27658Orientation.signs box27658_11_gram175_run0 0 0 0 7 (121801450877197) true = box27658_11_gram175_right := by decide +kernel

private def box27658_11_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram175_left.bind (run row27658Orientation.signs 32 0xb186b176b6a586756175b593b193b352954065ba86b9b5a6b296b6a5b6849174b5939053b671867164719870927098409740954065ba86b9b6a5b6956175b593b193905365326132987098409740954065ba619791742174b593b673527390535341427097409540b38450747632437140714231327021707310))).map Grid.toRows)
private def box27658_11_gram176_run0 : Option (Grid 12) := box27658_11_gram176_run0Rows.map Grid.ofRows
private theorem box27658_11_gram176_run0_eq : (box27658_11_gram175_left.bind (run row27658Orientation.signs 32 0xb186b176b6a586756175b593b193b352954065ba86b9b5a6b296b6a5b6849174b5939053b671867164719870927098409740954065ba86b9b6a5b6956175b593b193905365326132987098409740954065ba619791742174b593b673527390535341427097409540b38450747632437140714231327021707310)) = box27658_11_gram176_run0 := by decide +kernel

private def box27658_11_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram176_run0.bind (run row27658Orientation.signs 29 0xb186b176b6a586756175b593b193b352954065ba86b9b5a6b296b6a5b6849174b5939053b671867164719870927098409740954065ba86b9b6a5))).map Grid.toRows)
private def box27658_11_gram176_run32 : Option (Grid 12) := box27658_11_gram176_run32Rows.map Grid.ofRows
private theorem box27658_11_gram176_run32_eq : (box27658_11_gram176_run0.bind (run row27658Orientation.signs 29 0xb186b176b6a586756175b593b193b352954065ba86b9b5a6b296b6a5b6849174b5939053b671867164719870927098409740954065ba86b9b6a5)) = box27658_11_gram176_run32 := by decide +kernel

private theorem box27658_11_gram176_run : box27658_11_gram175_left.bind (run row27658Orientation.signs 61 0xb186b176b6a586756175b593b193b352954065ba86b9b5a6b296b6a5b6849174b5939053b671867164719870927098409740954065ba86b9b6a5b6956175b593b193905365326132987098409740954065ba619791742174b593b673527390535341427097409540b38450747632437140714231327021707310) = box27658_11_gram176_run32 :=
  run_from_eq row27658Orientation.signs 32 29 0xb186b176b6a586756175b593b193b352954065ba86b9b5a6b296b6a5b6849174b5939053b671867164719870927098409740954065ba86b9b6a5b6956175b593b193905365326132987098409740954065ba619791742174b593b673527390535341427097409540b38450747632437140714231327021707310 box27658_11_gram176_run0_eq (box27658_11_gram176_run32_eq)

def box27658_11_gram176 : Tree 12 := .close 61 0xb186b176b6a586756175b593b193b352954065ba86b9b5a6b296b6a5b6849174b5939053b671867164719870927098409740954065ba86b9b6a5b6956175b593b193905365326132987098409740954065ba619791742174b593b673527390535341427097409540b38450747632437140714231327021707310
private theorem box27658_11_gram176_checked : box27658_11_gram176.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram175_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram176_run (by decide +kernel)

private def box27658_11_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram175_right.bind (run row27658Orientation.signs 32 0xb6a5b593b683b5a2b372635286b1b781b681b2818671b26165bab5a6b296b176b6a5b6956175a2652174b593b1936532613292704270954065bab6959174b59352739053653253414231403197409540b384527361732173905376324371507140718270327021707310))).map Grid.toRows)
private def box27658_11_gram177_run0 : Option (Grid 12) := box27658_11_gram177_run0Rows.map Grid.ofRows
private theorem box27658_11_gram177_run0_eq : (box27658_11_gram175_right.bind (run row27658Orientation.signs 32 0xb6a5b593b683b5a2b372635286b1b781b681b2818671b26165bab5a6b296b176b6a5b6956175a2652174b593b1936532613292704270954065bab6959174b59352739053653253414231403197409540b384527361732173905376324371507140718270327021707310)) = box27658_11_gram177_run0 := by decide +kernel

private def box27658_11_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram177_run0.bind (run row27658Orientation.signs 21 0xb6a5b593b683b5a2b372635286b1b781b681b2818671b26165bab5a6b296b176b6a5b6956175a2652174))).map Grid.toRows)
private def box27658_11_gram177_run32 : Option (Grid 12) := box27658_11_gram177_run32Rows.map Grid.ofRows
private theorem box27658_11_gram177_run32_eq : (box27658_11_gram177_run0.bind (run row27658Orientation.signs 21 0xb6a5b593b683b5a2b372635286b1b781b681b2818671b26165bab5a6b296b176b6a5b6956175a2652174)) = box27658_11_gram177_run32 := by decide +kernel

private theorem box27658_11_gram177_run : box27658_11_gram175_right.bind (run row27658Orientation.signs 53 0xb6a5b593b683b5a2b372635286b1b781b681b2818671b26165bab5a6b296b176b6a5b6956175a2652174b593b1936532613292704270954065bab6959174b59352739053653253414231403197409540b384527361732173905376324371507140718270327021707310) = box27658_11_gram177_run32 :=
  run_from_eq row27658Orientation.signs 32 21 0xb6a5b593b683b5a2b372635286b1b781b681b2818671b26165bab5a6b296b176b6a5b6956175a2652174b593b1936532613292704270954065bab6959174b59352739053653253414231403197409540b384527361732173905376324371507140718270327021707310 box27658_11_gram177_run0_eq (box27658_11_gram177_run32_eq)

def box27658_11_gram177 : Tree 12 := .close 53 0xb6a5b593b683b5a2b372635286b1b781b681b2818671b26165bab5a6b296b176b6a5b6956175a2652174b593b1936532613292704270954065bab6959174b59352739053653253414231403197409540b384527361732173905376324371507140718270327021707310
private theorem box27658_11_gram177_checked : box27658_11_gram177.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram175_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram177_run (by decide +kernel)

def box27658_11_gram175 : Tree 12 := .split 22 0xb781b193b740954091409174b08390535341403197409540b384b18490538571847154714371807150717310 0 7 (121801450877197) box27658_11_gram176 box27658_11_gram177
private theorem box27658_11_gram175_checked : box27658_11_gram175.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram174_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram175_run box27658_11_gram175_left_eq box27658_11_gram175_right_eq box27658_11_gram176_checked box27658_11_gram177_checked

private def box27658_11_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram174_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59265b593b1a2b621b321927065bab5a6b296b6a56175a2659265a165b593b1936152b621b32165bab296b593b1936152b621b321954065ba6197b2969174b593b19392539053b6219270974095406197b296b695b2849174b593b1939253905365326132b281827152714271927021709740954091742174b193905342709740954050749053407153414031b384b184b283827342537632847154714371507132707310))).map Grid.toRows)
private def box27658_11_gram178_run0 : Option (Grid 12) := box27658_11_gram178_run0Rows.map Grid.ofRows
private theorem box27658_11_gram178_run0_eq : (box27658_11_gram174_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59265b593b1a2b621b321927065bab5a6b296b6a56175a2659265a165b593b1936152b621b32165bab296b593b1936152b621b321954065ba6197b2969174b593b19392539053b6219270974095406197b296b695b2849174b593b1939253905365326132b281827152714271927021709740954091742174b193905342709740954050749053407153414031b384b184b283827342537632847154714371507132707310)) = box27658_11_gram178_run0 := by decide +kernel

private def box27658_11_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram178_run0.bind (run row27658Orientation.signs 32 0x21b8b296b6a59265b593b1a2b621b321927065bab5a6b296b6a56175a2659265a165b593b1936152b621b32165bab296b593b1936152b621b321954065ba6197b2969174b593b19392539053b6219270974095406197b296b695b2849174b593b1939253905365326132))).map Grid.toRows)
private def box27658_11_gram178_run32 : Option (Grid 12) := box27658_11_gram178_run32Rows.map Grid.ofRows
private theorem box27658_11_gram178_run32_eq : (box27658_11_gram178_run0.bind (run row27658Orientation.signs 32 0x21b8b296b6a59265b593b1a2b621b321927065bab5a6b296b6a56175a2659265a165b593b1936152b621b32165bab296b593b1936152b621b321954065ba6197b2969174b593b19392539053b6219270974095406197b296b695b2849174b593b1939253905365326132)) = box27658_11_gram178_run32 := by decide +kernel

private def box27658_11_gram178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram178_run32.bind (run row27658Orientation.signs 21 0x21b8b296b6a59265b593b1a2b621b321927065bab5a6b296b6a56175a2659265a165b593b1936152b621))).map Grid.toRows)
private def box27658_11_gram178_run64 : Option (Grid 12) := box27658_11_gram178_run64Rows.map Grid.ofRows
private theorem box27658_11_gram178_run64_eq : (box27658_11_gram178_run32.bind (run row27658Orientation.signs 21 0x21b8b296b6a59265b593b1a2b621b321927065bab5a6b296b6a56175a2659265a165b593b1936152b621)) = box27658_11_gram178_run64 := by decide +kernel

private theorem box27658_11_gram178_run : box27658_11_gram174_right.bind (run row27658Orientation.signs 85 0x21b8b296b6a59265b593b1a2b621b321927065bab5a6b296b6a56175a2659265a165b593b1936152b621b32165bab296b593b1936152b621b321954065ba6197b2969174b593b19392539053b6219270974095406197b296b695b2849174b593b1939253905365326132b281827152714271927021709740954091742174b193905342709740954050749053407153414031b384b184b283827342537632847154714371507132707310) = box27658_11_gram178_run64 :=
  run_from_eq row27658Orientation.signs 32 53 0x21b8b296b6a59265b593b1a2b621b321927065bab5a6b296b6a56175a2659265a165b593b1936152b621b32165bab296b593b1936152b621b321954065ba6197b2969174b593b19392539053b6219270974095406197b296b695b2849174b593b1939253905365326132b281827152714271927021709740954091742174b193905342709740954050749053407153414031b384b184b283827342537632847154714371507132707310 box27658_11_gram178_run0_eq (run_from_eq row27658Orientation.signs 32 21 0x21b8b296b6a59265b593b1a2b621b321927065bab5a6b296b6a56175a2659265a165b593b1936152b621b32165bab296b593b1936152b621b321954065ba6197b2969174b593b19392539053b6219270974095406197b296b695b2849174b593b1939253905365326132 box27658_11_gram178_run32_eq (box27658_11_gram178_run64_eq))

def box27658_11_gram178 : Tree 12 := .close 85 0x21b8b296b6a59265b593b1a2b621b321927065bab5a6b296b6a56175a2659265a165b593b1936152b621b32165bab296b593b1936152b621b321954065ba6197b2969174b593b19392539053b6219270974095406197b296b695b2849174b593b1939253905365326132b281827152714271927021709740954091742174b193905342709740954050749053407153414031b384b184b283827342537632847154714371507132707310
private theorem box27658_11_gram178_checked : box27658_11_gram178.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram174_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram178_run (by decide +kernel)

def box27658_11_gram174 : Tree 12 := .split 10 0x5341403195409053867276324371507132707310 1 7 (-74790278323903) box27658_11_gram175 box27658_11_gram178
private theorem box27658_11_gram174_checked : box27658_11_gram174.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram170_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram174_run box27658_11_gram174_left_eq box27658_11_gram174_right_eq box27658_11_gram175_checked box27658_11_gram178_checked

def box27658_11_gram170 : Tree 12 := .split 22 0xb384917490535341435097409540905353414031435095409753905385415341403143509540547143715071 0 7 (119075668282319) box27658_11_gram171 box27658_11_gram174
private theorem box27658_11_gram170_checked : box27658_11_gram170.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram162_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram170_run box27658_11_gram170_left_eq box27658_11_gram170_right_eq box27658_11_gram171_checked box27658_11_gram174_checked

def box27658_11_gram162 : Tree 12 := .split 0 0x0 1 7 (-79306309678434) box27658_11_gram163 box27658_11_gram170
theorem box27658_11_gram162_checked : box27658_11_gram162.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram161_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram162_run box27658_11_gram162_left_eq box27658_11_gram162_right_eq box27658_11_gram163_checked box27658_11_gram170_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
