module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.Bounds

/-! # Gram checks for row 27658 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram136_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27658_13_gram158_run0 : Option (Grid 12) := box27658_13_gram158_run0Rows.map Grid.ofRows
private theorem box27658_13_gram158_run0_eq : (box27658_13_gram136_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_13_gram158_run0 := by decide +kernel

private theorem box27658_13_gram158_run : box27658_13_gram136_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_13_gram158_run0 :=
  box27658_13_gram158_run0_eq

private def box27658_13_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram158_run0 0 0 0 7 (103042240583208) false).map Grid.toRows)
private def box27658_13_gram158_left : Option (Grid 12) := box27658_13_gram158_leftRows.map Grid.ofRows
private theorem box27658_13_gram158_left_eq : splitChild? row27658Orientation.signs box27658_13_gram158_run0 0 0 0 7 (103042240583208) false = box27658_13_gram158_left := by decide +kernel

private def box27658_13_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram158_run0 0 0 0 7 (103042240583208) true).map Grid.toRows)
private def box27658_13_gram158_right : Option (Grid 12) := box27658_13_gram158_rightRows.map Grid.ofRows
private theorem box27658_13_gram158_right_eq : splitChild? row27658Orientation.signs box27658_13_gram158_run0 0 0 0 7 (103042240583208) true = box27658_13_gram158_right := by decide +kernel

private def box27658_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram158_left.bind (run row27658Orientation.signs 18 0xb281b1938271b29092702130b397b0845074b08391738073425343714071327097307310))).map Grid.toRows)
private def box27658_13_gram159_run0 : Option (Grid 12) := box27658_13_gram159_run0Rows.map Grid.ofRows
private theorem box27658_13_gram159_run0_eq : (box27658_13_gram158_left.bind (run row27658Orientation.signs 18 0xb281b1938271b29092702130b397b0845074b08391738073425343714071327097307310)) = box27658_13_gram159_run0 := by decide +kernel

private theorem box27658_13_gram159_run : box27658_13_gram158_left.bind (run row27658Orientation.signs 18 0xb281b1938271b29092702130b397b0845074b08391738073425343714071327097307310) = box27658_13_gram159_run0 :=
  box27658_13_gram159_run0_eq

private def box27658_13_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram159_run0 0 0 1 7 (-76916731102028) false).map Grid.toRows)
private def box27658_13_gram159_left : Option (Grid 12) := box27658_13_gram159_leftRows.map Grid.ofRows
private theorem box27658_13_gram159_left_eq : splitChild? row27658Orientation.signs box27658_13_gram159_run0 0 0 1 7 (-76916731102028) false = box27658_13_gram159_left := by decide +kernel

private def box27658_13_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram159_run0 0 0 1 7 (-76916731102028) true).map Grid.toRows)
private def box27658_13_gram159_right : Option (Grid 12) := box27658_13_gram159_rightRows.map Grid.ofRows
private theorem box27658_13_gram159_right_eq : splitChild? row27658Orientation.signs box27658_13_gram159_run0 0 0 1 7 (-76916731102028) true = box27658_13_gram159_right := by decide +kernel

private def box27658_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram159_left.bind (run row27658Orientation.signs 8 0xb0848073847154718071507140717310))).map Grid.toRows)
private def box27658_13_gram160_run0 : Option (Grid 12) := box27658_13_gram160_run0Rows.map Grid.ofRows
private theorem box27658_13_gram160_run0_eq : (box27658_13_gram159_left.bind (run row27658Orientation.signs 8 0xb0848073847154718071507140717310)) = box27658_13_gram160_run0 := by decide +kernel

private theorem box27658_13_gram160_run : box27658_13_gram159_left.bind (run row27658Orientation.signs 8 0xb0848073847154718071507140717310) = box27658_13_gram160_run0 :=
  box27658_13_gram160_run0_eq

private def box27658_13_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram160_run0 0 0 0 7 (97659387120288) false).map Grid.toRows)
private def box27658_13_gram160_left : Option (Grid 12) := box27658_13_gram160_leftRows.map Grid.ofRows
private theorem box27658_13_gram160_left_eq : splitChild? row27658Orientation.signs box27658_13_gram160_run0 0 0 0 7 (97659387120288) false = box27658_13_gram160_left := by decide +kernel

private def box27658_13_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram160_run0 0 0 0 7 (97659387120288) true).map Grid.toRows)
private def box27658_13_gram160_right : Option (Grid 12) := box27658_13_gram160_rightRows.map Grid.ofRows
private theorem box27658_13_gram160_right_eq : splitChild? row27658Orientation.signs box27658_13_gram160_run0 0 0 0 7 (97659387120288) true = box27658_13_gram160_right := by decide +kernel

private def box27658_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram160_left.bind (run row27658Orientation.signs 32 0x108381b2b18282b1b281b296b18492538132b62184708270b17095405310b296b284b0848273807392536132827152714271507140719231327091702170974095407310))).map Grid.toRows)
private def box27658_13_gram161_run0 : Option (Grid 12) := box27658_13_gram161_run0Rows.map Grid.ofRows
private theorem box27658_13_gram161_run0_eq : (box27658_13_gram160_left.bind (run row27658Orientation.signs 32 0x108381b2b18282b1b281b296b18492538132b62184708270b17095405310b296b284b0848273807392536132827152714271507140719231327091702170974095407310)) = box27658_13_gram161_run0 := by decide +kernel

private def box27658_13_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram161_run0.bind (run row27658Orientation.signs 2 0x108381b2))).map Grid.toRows)
private def box27658_13_gram161_run32 : Option (Grid 12) := box27658_13_gram161_run32Rows.map Grid.ofRows
private theorem box27658_13_gram161_run32_eq : (box27658_13_gram161_run0.bind (run row27658Orientation.signs 2 0x108381b2)) = box27658_13_gram161_run32 := by decide +kernel

private theorem box27658_13_gram161_run : box27658_13_gram160_left.bind (run row27658Orientation.signs 34 0x108381b2b18282b1b281b296b18492538132b62184708270b17095405310b296b284b0848273807392536132827152714271507140719231327091702170974095407310) = box27658_13_gram161_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x108381b2b18282b1b281b296b18492538132b62184708270b17095405310b296b284b0848273807392536132827152714271507140719231327091702170974095407310 box27658_13_gram161_run0_eq (box27658_13_gram161_run32_eq)

def box27658_13_gram161 : Tree 12 := .close 34 0x108381b2b18282b1b281b296b18492538132b62184708270b17095405310b296b284b0848273807392536132827152714271507140719231327091702170974095407310
private theorem box27658_13_gram161_checked : box27658_13_gram161.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram160_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram161_run (by decide +kernel)

private def box27658_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram160_right.bind (run row27658Orientation.signs 32 0x817484b2b48282b1b281b296b184925381328471b6218270954081305310b296b284b184827381738073925390536132b2815271427180715071407153213270b170217095407310))).map Grid.toRows)
private def box27658_13_gram162_run0 : Option (Grid 12) := box27658_13_gram162_run0Rows.map Grid.ofRows
private theorem box27658_13_gram162_run0_eq : (box27658_13_gram160_right.bind (run row27658Orientation.signs 32 0x817484b2b48282b1b281b296b184925381328471b6218270954081305310b296b284b184827381738073925390536132b2815271427180715071407153213270b170217095407310)) = box27658_13_gram162_run0 := by decide +kernel

private def box27658_13_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram162_run0.bind (run row27658Orientation.signs 4 0x817484b2b48282b1))).map Grid.toRows)
private def box27658_13_gram162_run32 : Option (Grid 12) := box27658_13_gram162_run32Rows.map Grid.ofRows
private theorem box27658_13_gram162_run32_eq : (box27658_13_gram162_run0.bind (run row27658Orientation.signs 4 0x817484b2b48282b1)) = box27658_13_gram162_run32 := by decide +kernel

private theorem box27658_13_gram162_run : box27658_13_gram160_right.bind (run row27658Orientation.signs 36 0x817484b2b48282b1b281b296b184925381328471b6218270954081305310b296b284b184827381738073925390536132b2815271427180715071407153213270b170217095407310) = box27658_13_gram162_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x817484b2b48282b1b281b296b184925381328471b6218270954081305310b296b284b184827381738073925390536132b2815271427180715071407153213270b170217095407310 box27658_13_gram162_run0_eq (box27658_13_gram162_run32_eq)

def box27658_13_gram162 : Tree 12 := .close 36 0x817484b2b48282b1b281b296b184925381328471b6218270954081305310b296b284b184827381738073925390536132b2815271427180715071407153213270b170217095407310
private theorem box27658_13_gram162_checked : box27658_13_gram162.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram160_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram162_run (by decide +kernel)

def box27658_13_gram160 : Tree 12 := .split 8 0xb0848073847154718071507140717310 0 7 (97659387120288) box27658_13_gram161 box27658_13_gram162
private theorem box27658_13_gram160_checked : box27658_13_gram160.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram159_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram160_run box27658_13_gram160_left_eq box27658_13_gram160_right_eq box27658_13_gram161_checked box27658_13_gram162_checked

private def box27658_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram159_right.bind (run row27658Orientation.signs 32 0x86b9b296b6219840b2969253b6216132b170954053103210b397b296b284b0848073b643b2818471547143718271527142715071407192314370327021707310))).map Grid.toRows)
private def box27658_13_gram163_run0 : Option (Grid 12) := box27658_13_gram163_run0Rows.map Grid.ofRows
private theorem box27658_13_gram163_run0_eq : (box27658_13_gram159_right.bind (run row27658Orientation.signs 32 0x86b9b296b6219840b2969253b6216132b170954053103210b397b296b284b0848073b643b2818471547143718271527142715071407192314370327021707310)) = box27658_13_gram163_run0 := by decide +kernel

private theorem box27658_13_gram163_run : box27658_13_gram159_right.bind (run row27658Orientation.signs 32 0x86b9b296b6219840b2969253b6216132b170954053103210b397b296b284b0848073b643b2818471547143718271527142715071407192314370327021707310) = box27658_13_gram163_run0 :=
  box27658_13_gram163_run0_eq

private def box27658_13_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram163_run0 0 0 0 7 (97659387120288) false).map Grid.toRows)
private def box27658_13_gram163_left : Option (Grid 12) := box27658_13_gram163_leftRows.map Grid.ofRows
private theorem box27658_13_gram163_left_eq : splitChild? row27658Orientation.signs box27658_13_gram163_run0 0 0 0 7 (97659387120288) false = box27658_13_gram163_left := by decide +kernel

private def box27658_13_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram163_run0 0 0 0 7 (97659387120288) true).map Grid.toRows)
private def box27658_13_gram163_right : Option (Grid 12) := box27658_13_gram163_rightRows.map Grid.ofRows
private theorem box27658_13_gram163_right_eq : splitChild? row27658Orientation.signs box27658_13_gram163_run0 0 0 0 7 (97659387120288) true = box27658_13_gram163_right := by decide +kernel

private def box27658_13_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram163_left.bind (run row27658Orientation.signs 22 0x817484b2b28182708130b296b184b683867380739253813252714271b6218621762184703270b17021707310))).map Grid.toRows)
private def box27658_13_gram164_run0 : Option (Grid 12) := box27658_13_gram164_run0Rows.map Grid.ofRows
private theorem box27658_13_gram164_run0_eq : (box27658_13_gram163_left.bind (run row27658Orientation.signs 22 0x817484b2b28182708130b296b184b683867380739253813252714271b6218621762184703270b17021707310)) = box27658_13_gram164_run0 := by decide +kernel

private theorem box27658_13_gram164_run : box27658_13_gram163_left.bind (run row27658Orientation.signs 22 0x817484b2b28182708130b296b184b683867380739253813252714271b6218621762184703270b17021707310) = box27658_13_gram164_run0 :=
  box27658_13_gram164_run0_eq

def box27658_13_gram164 : Tree 12 := .close 22 0x817484b2b28182708130b296b184b683867380739253813252714271b6218621762184703270b17021707310
private theorem box27658_13_gram164_checked : box27658_13_gram164.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram163_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram164_run (by decide +kernel)

private def box27658_13_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram163_right.bind (run row27658Orientation.signs 18 0x817484b2b2818270b296b184807392538132527142718071b62182703270b17021707310))).map Grid.toRows)
private def box27658_13_gram165_run0 : Option (Grid 12) := box27658_13_gram165_run0Rows.map Grid.ofRows
private theorem box27658_13_gram165_run0_eq : (box27658_13_gram163_right.bind (run row27658Orientation.signs 18 0x817484b2b2818270b296b184807392538132527142718071b62182703270b17021707310)) = box27658_13_gram165_run0 := by decide +kernel

private theorem box27658_13_gram165_run : box27658_13_gram163_right.bind (run row27658Orientation.signs 18 0x817484b2b2818270b296b184807392538132527142718071b62182703270b17021707310) = box27658_13_gram165_run0 :=
  box27658_13_gram165_run0_eq

def box27658_13_gram165 : Tree 12 := .close 18 0x817484b2b2818270b296b184807392538132527142718071b62182703270b17021707310
private theorem box27658_13_gram165_checked : box27658_13_gram165.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram163_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram165_run (by decide +kernel)

def box27658_13_gram163 : Tree 12 := .split 32 0x86b9b296b6219840b2969253b6216132b170954053103210b397b296b284b0848073b643b2818471547143718271527142715071407192314370327021707310 0 7 (97659387120288) box27658_13_gram164 box27658_13_gram165
private theorem box27658_13_gram163_checked : box27658_13_gram163.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram159_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram163_run box27658_13_gram163_left_eq box27658_13_gram163_right_eq box27658_13_gram164_checked box27658_13_gram165_checked

def box27658_13_gram159 : Tree 12 := .split 18 0xb281b1938271b29092702130b397b0845074b08391738073425343714071327097307310 1 7 (-76916731102028) box27658_13_gram160 box27658_13_gram163
private theorem box27658_13_gram159_checked : box27658_13_gram159.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram158_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram159_run box27658_13_gram159_left_eq box27658_13_gram159_right_eq box27658_13_gram160_checked box27658_13_gram163_checked

private def box27658_13_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram158_right.bind (run row27658Orientation.signs 10 0xb384975340314350954021304371507132707310))).map Grid.toRows)
private def box27658_13_gram166_run0 : Option (Grid 12) := box27658_13_gram166_run0Rows.map Grid.ofRows
private theorem box27658_13_gram166_run0_eq : (box27658_13_gram158_right.bind (run row27658Orientation.signs 10 0xb384975340314350954021304371507132707310)) = box27658_13_gram166_run0 := by decide +kernel

private theorem box27658_13_gram166_run : box27658_13_gram158_right.bind (run row27658Orientation.signs 10 0xb384975340314350954021304371507132707310) = box27658_13_gram166_run0 :=
  box27658_13_gram166_run0_eq

private def box27658_13_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram166_run0 0 0 1 7 (-76916731102028) false).map Grid.toRows)
private def box27658_13_gram166_left : Option (Grid 12) := box27658_13_gram166_leftRows.map Grid.ofRows
private theorem box27658_13_gram166_left_eq : splitChild? row27658Orientation.signs box27658_13_gram166_run0 0 0 1 7 (-76916731102028) false = box27658_13_gram166_left := by decide +kernel

private def box27658_13_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram166_run0 0 0 1 7 (-76916731102028) true).map Grid.toRows)
private def box27658_13_gram166_right : Option (Grid 12) := box27658_13_gram166_rightRows.map Grid.ofRows
private theorem box27658_13_gram166_right_eq : splitChild? row27658Orientation.signs box27658_13_gram166_run0 0 0 1 7 (-76916731102028) true = box27658_13_gram166_right := by decide +kernel

private def box27658_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram166_left.bind (run row27658Orientation.signs 20 0xb193917497409053534195402130b384b0845074b083847154714371807150714071423132707310))).map Grid.toRows)
private def box27658_13_gram167_run0 : Option (Grid 12) := box27658_13_gram167_run0Rows.map Grid.ofRows
private theorem box27658_13_gram167_run0_eq : (box27658_13_gram166_left.bind (run row27658Orientation.signs 20 0xb193917497409053534195402130b384b0845074b083847154714371807150714071423132707310)) = box27658_13_gram167_run0 := by decide +kernel

private theorem box27658_13_gram167_run : box27658_13_gram166_left.bind (run row27658Orientation.signs 20 0xb193917497409053534195402130b384b0845074b083847154714371807150714071423132707310) = box27658_13_gram167_run0 :=
  box27658_13_gram167_run0_eq

private def box27658_13_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram167_run0 0 0 0 7 (108425094046128) false).map Grid.toRows)
private def box27658_13_gram167_left : Option (Grid 12) := box27658_13_gram167_leftRows.map Grid.ofRows
private theorem box27658_13_gram167_left_eq : splitChild? row27658Orientation.signs box27658_13_gram167_run0 0 0 0 7 (108425094046128) false = box27658_13_gram167_left := by decide +kernel

private def box27658_13_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram167_run0 0 0 0 7 (108425094046128) true).map Grid.toRows)
private def box27658_13_gram167_right : Option (Grid 12) := box27658_13_gram167_rightRows.map Grid.ofRows
private theorem box27658_13_gram167_right_eq : splitChild? row27658Orientation.signs box27658_13_gram167_run0 0 0 0 7 (108425094046128) true = box27658_13_gram167_right := by decide +kernel

private def box27658_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram167_left.bind (run row27658Orientation.signs 32 0x21b8b2969265b184817484b2b482954065bab5a6b2969265b683925390536352862165ba86b9b5936152b621b321987098409740954065bab29692539053b281b621b5409540b296b284b184b0849253905365328471b62182704270954081305310b296807392539053b643647276326132b2814371827152714271507140715321b29092704270327021707310))).map Grid.toRows)
private def box27658_13_gram168_run0 : Option (Grid 12) := box27658_13_gram168_run0Rows.map Grid.ofRows
private theorem box27658_13_gram168_run0_eq : (box27658_13_gram167_left.bind (run row27658Orientation.signs 32 0x21b8b2969265b184817484b2b482954065bab5a6b2969265b683925390536352862165ba86b9b5936152b621b321987098409740954065bab29692539053b281b621b5409540b296b284b184b0849253905365328471b62182704270954081305310b296807392539053b643647276326132b2814371827152714271507140715321b29092704270327021707310)) = box27658_13_gram168_run0 := by decide +kernel

private def box27658_13_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram168_run0.bind (run row27658Orientation.signs 32 0x21b8b2969265b184817484b2b482954065bab5a6b2969265b683925390536352862165ba86b9b5936152b621b321987098409740954065bab29692539053b281b621b5409540b296b284b184b084))).map Grid.toRows)
private def box27658_13_gram168_run32 : Option (Grid 12) := box27658_13_gram168_run32Rows.map Grid.ofRows
private theorem box27658_13_gram168_run32_eq : (box27658_13_gram168_run0.bind (run row27658Orientation.signs 32 0x21b8b2969265b184817484b2b482954065bab5a6b2969265b683925390536352862165ba86b9b5936152b621b321987098409740954065bab29692539053b281b621b5409540b296b284b184b084)) = box27658_13_gram168_run32 := by decide +kernel

private def box27658_13_gram168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram168_run32.bind (run row27658Orientation.signs 7 0x21b8b2969265b184817484b2b482))).map Grid.toRows)
private def box27658_13_gram168_run64 : Option (Grid 12) := box27658_13_gram168_run64Rows.map Grid.ofRows
private theorem box27658_13_gram168_run64_eq : (box27658_13_gram168_run32.bind (run row27658Orientation.signs 7 0x21b8b2969265b184817484b2b482)) = box27658_13_gram168_run64 := by decide +kernel

private theorem box27658_13_gram168_run : box27658_13_gram167_left.bind (run row27658Orientation.signs 71 0x21b8b2969265b184817484b2b482954065bab5a6b2969265b683925390536352862165ba86b9b5936152b621b321987098409740954065bab29692539053b281b621b5409540b296b284b184b0849253905365328471b62182704270954081305310b296807392539053b643647276326132b2814371827152714271507140715321b29092704270327021707310) = box27658_13_gram168_run64 :=
  run_from_eq row27658Orientation.signs 32 39 0x21b8b2969265b184817484b2b482954065bab5a6b2969265b683925390536352862165ba86b9b5936152b621b321987098409740954065bab29692539053b281b621b5409540b296b284b184b0849253905365328471b62182704270954081305310b296807392539053b643647276326132b2814371827152714271507140715321b29092704270327021707310 box27658_13_gram168_run0_eq (run_from_eq row27658Orientation.signs 32 7 0x21b8b2969265b184817484b2b482954065bab5a6b2969265b683925390536352862165ba86b9b5936152b621b321987098409740954065bab29692539053b281b621b5409540b296b284b184b084 box27658_13_gram168_run32_eq (box27658_13_gram168_run64_eq))

def box27658_13_gram168 : Tree 12 := .close 71 0x21b8b2969265b184817484b2b482954065bab5a6b2969265b683925390536352862165ba86b9b5936152b621b321987098409740954065bab29692539053b281b621b5409540b296b284b184b0849253905365328471b62182704270954081305310b296807392539053b643647276326132b2814371827152714271507140715321b29092704270327021707310
private theorem box27658_13_gram168_checked : box27658_13_gram168.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram167_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram168_run (by decide +kernel)

private def box27658_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram167_right.bind (run row27658Orientation.signs 32 0x86b9b296b621b296b193b621b2969174b193b621987092709840974095406197b2969174b19392539053b62197409540b2969174b1939253905397409540b695b284917490535071534186214270b5409540b384b084507480739053867276326132b2814371827152714271807150714071b290927042703270217097407310))).map Grid.toRows)
private def box27658_13_gram169_run0 : Option (Grid 12) := box27658_13_gram169_run0Rows.map Grid.ofRows
private theorem box27658_13_gram169_run0_eq : (box27658_13_gram167_right.bind (run row27658Orientation.signs 32 0x86b9b296b621b296b193b621b2969174b193b621987092709840974095406197b2969174b19392539053b62197409540b2969174b1939253905397409540b695b284917490535071534186214270b5409540b384b084507480739053867276326132b2814371827152714271807150714071b290927042703270217097407310)) = box27658_13_gram169_run0 := by decide +kernel

private def box27658_13_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram169_run0.bind (run row27658Orientation.signs 32 0x86b9b296b621b296b193b621b2969174b193b621987092709840974095406197b2969174b19392539053b62197409540b2969174b1939253905397409540b695))).map Grid.toRows)
private def box27658_13_gram169_run32 : Option (Grid 12) := box27658_13_gram169_run32Rows.map Grid.ofRows
private theorem box27658_13_gram169_run32_eq : (box27658_13_gram169_run0.bind (run row27658Orientation.signs 32 0x86b9b296b621b296b193b621b2969174b193b621987092709840974095406197b2969174b19392539053b62197409540b2969174b1939253905397409540b695)) = box27658_13_gram169_run32 := by decide +kernel

private theorem box27658_13_gram169_run : box27658_13_gram167_right.bind (run row27658Orientation.signs 64 0x86b9b296b621b296b193b621b2969174b193b621987092709840974095406197b2969174b19392539053b62197409540b2969174b1939253905397409540b695b284917490535071534186214270b5409540b384b084507480739053867276326132b2814371827152714271807150714071b290927042703270217097407310) = box27658_13_gram169_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0x86b9b296b621b296b193b621b2969174b193b621987092709840974095406197b2969174b19392539053b62197409540b2969174b1939253905397409540b695b284917490535071534186214270b5409540b384b084507480739053867276326132b2814371827152714271807150714071b290927042703270217097407310 box27658_13_gram169_run0_eq (box27658_13_gram169_run32_eq)

private def box27658_13_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram169_run32 0 0 1 7 (-79651977713123) false).map Grid.toRows)
private def box27658_13_gram169_left : Option (Grid 12) := box27658_13_gram169_leftRows.map Grid.ofRows
private theorem box27658_13_gram169_left_eq : splitChild? row27658Orientation.signs box27658_13_gram169_run32 0 0 1 7 (-79651977713123) false = box27658_13_gram169_left := by decide +kernel

private def box27658_13_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram169_run32 0 0 1 7 (-79651977713123) true).map Grid.toRows)
private def box27658_13_gram169_right : Option (Grid 12) := box27658_13_gram169_rightRows.map Grid.ofRows
private theorem box27658_13_gram169_right_eq : splitChild? row27658Orientation.signs box27658_13_gram169_run32 0 0 1 7 (-79651977713123) true = box27658_13_gram169_right := by decide +kernel

private def box27658_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram169_left.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a59265b593b683867363526152b781b321954065ba86b9b296b184b593b1939253905386326532847182715341b62198709840b740974095406197b384b284b184b193817376326132847154714371827152714271807150714071b321327021707310))).map Grid.toRows)
private def box27658_13_gram170_run0 : Option (Grid 12) := box27658_13_gram170_run0Rows.map Grid.ofRows
private theorem box27658_13_gram170_run0_eq : (box27658_13_gram169_left.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a59265b593b683867363526152b781b321954065ba86b9b296b184b593b1939253905386326532847182715341b62198709840b740974095406197b384b284b184b193817376326132847154714371827152714271807150714071b321327021707310)) = box27658_13_gram170_run0 := by decide +kernel

private def box27658_13_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram170_run0.bind (run row27658Orientation.signs 21 0x21b8b296b176b6a59265b593b683867363526152b781b321954065ba86b9b296b184b593b19392539053))).map Grid.toRows)
private def box27658_13_gram170_run32 : Option (Grid 12) := box27658_13_gram170_run32Rows.map Grid.ofRows
private theorem box27658_13_gram170_run32_eq : (box27658_13_gram170_run0.bind (run row27658Orientation.signs 21 0x21b8b296b176b6a59265b593b683867363526152b781b321954065ba86b9b296b184b593b19392539053)) = box27658_13_gram170_run32 := by decide +kernel

private theorem box27658_13_gram170_run : box27658_13_gram169_left.bind (run row27658Orientation.signs 53 0x21b8b296b176b6a59265b593b683867363526152b781b321954065ba86b9b296b184b593b1939253905386326532847182715341b62198709840b740974095406197b384b284b184b193817376326132847154714371827152714271807150714071b321327021707310) = box27658_13_gram170_run32 :=
  run_from_eq row27658Orientation.signs 32 21 0x21b8b296b176b6a59265b593b683867363526152b781b321954065ba86b9b296b184b593b1939253905386326532847182715341b62198709840b740974095406197b384b284b184b193817376326132847154714371827152714271807150714071b321327021707310 box27658_13_gram170_run0_eq (box27658_13_gram170_run32_eq)

def box27658_13_gram170 : Tree 12 := .close 53 0x21b8b296b176b6a59265b593b683867363526152b781b321954065ba86b9b296b184b593b1939253905386326532847182715341b62198709840b740974095406197b384b284b184b193817376326132847154714371827152714271807150714071b321327021707310
private theorem box27658_13_gram170_checked : box27658_13_gram170.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram169_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram170_run (by decide +kernel)

private def box27658_13_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram169_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59265b184b593b6838673925363526532847182715341b321954065ba86b9b296b184b593b193b683867381739253905376328471547153714371527150714071b321327021707310))).map Grid.toRows)
private def box27658_13_gram171_run0 : Option (Grid 12) := box27658_13_gram171_run0Rows.map Grid.ofRows
private theorem box27658_13_gram171_run0_eq : (box27658_13_gram169_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59265b184b593b6838673925363526532847182715341b321954065ba86b9b296b184b593b193b683867381739253905376328471547153714371527150714071b321327021707310)) = box27658_13_gram171_run0 := by decide +kernel

private def box27658_13_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram171_run0.bind (run row27658Orientation.signs 7 0x21b8b296b6a59265b184b593b683))).map Grid.toRows)
private def box27658_13_gram171_run32 : Option (Grid 12) := box27658_13_gram171_run32Rows.map Grid.ofRows
private theorem box27658_13_gram171_run32_eq : (box27658_13_gram171_run0.bind (run row27658Orientation.signs 7 0x21b8b296b6a59265b184b593b683)) = box27658_13_gram171_run32 := by decide +kernel

private theorem box27658_13_gram171_run : box27658_13_gram169_right.bind (run row27658Orientation.signs 39 0x21b8b296b6a59265b184b593b6838673925363526532847182715341b321954065ba86b9b296b184b593b193b683867381739253905376328471547153714371527150714071b321327021707310) = box27658_13_gram171_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x21b8b296b6a59265b184b593b6838673925363526532847182715341b321954065ba86b9b296b184b593b193b683867381739253905376328471547153714371527150714071b321327021707310 box27658_13_gram171_run0_eq (box27658_13_gram171_run32_eq)

def box27658_13_gram171 : Tree 12 := .close 39 0x21b8b296b6a59265b184b593b6838673925363526532847182715341b321954065ba86b9b296b184b593b193b683867381739253905376328471547153714371527150714071b321327021707310
private theorem box27658_13_gram171_checked : box27658_13_gram171.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram169_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram171_run (by decide +kernel)

def box27658_13_gram169 : Tree 12 := .split 64 0x86b9b296b621b296b193b621b2969174b193b621987092709840974095406197b2969174b19392539053b62197409540b2969174b1939253905397409540b695b284917490535071534186214270b5409540b384b084507480739053867276326132b2814371827152714271807150714071b290927042703270217097407310 1 7 (-79651977713123) box27658_13_gram170 box27658_13_gram171
private theorem box27658_13_gram169_checked : box27658_13_gram169.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram167_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram169_run box27658_13_gram169_left_eq box27658_13_gram169_right_eq box27658_13_gram170_checked box27658_13_gram171_checked

def box27658_13_gram167 : Tree 12 := .split 20 0xb193917497409053534195402130b384b0845074b083847154714371807150714071423132707310 0 7 (108425094046128) box27658_13_gram168 box27658_13_gram169
private theorem box27658_13_gram167_checked : box27658_13_gram167.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram166_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram167_run box27658_13_gram167_left_eq box27658_13_gram167_right_eq box27658_13_gram168_checked box27658_13_gram169_checked

private def box27658_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram166_right.bind (run row27658Orientation.signs 28 0x9174b193974090539540b3849053534143509540905350715341954091405074b28380728471547143718271527150714071425121707310))).map Grid.toRows)
private def box27658_13_gram172_run0 : Option (Grid 12) := box27658_13_gram172_run0Rows.map Grid.ofRows
private theorem box27658_13_gram172_run0_eq : (box27658_13_gram166_right.bind (run row27658Orientation.signs 28 0x9174b193974090539540b3849053534143509540905350715341954091405074b28380728471547143718271527150714071425121707310)) = box27658_13_gram172_run0 := by decide +kernel

private theorem box27658_13_gram172_run : box27658_13_gram166_right.bind (run row27658Orientation.signs 28 0x9174b193974090539540b3849053534143509540905350715341954091405074b28380728471547143718271527150714071425121707310) = box27658_13_gram172_run0 :=
  box27658_13_gram172_run0_eq

private def box27658_13_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram172_run0 0 0 0 7 (108425094046128) false).map Grid.toRows)
private def box27658_13_gram172_left : Option (Grid 12) := box27658_13_gram172_leftRows.map Grid.ofRows
private theorem box27658_13_gram172_left_eq : splitChild? row27658Orientation.signs box27658_13_gram172_run0 0 0 0 7 (108425094046128) false = box27658_13_gram172_left := by decide +kernel

private def box27658_13_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram172_run0 0 0 0 7 (108425094046128) true).map Grid.toRows)
private def box27658_13_gram172_right : Option (Grid 12) := box27658_13_gram172_rightRows.map Grid.ofRows
private theorem box27658_13_gram172_right_eq : splitChild? row27658Orientation.signs box27658_13_gram172_run0 0 0 0 7 (108425094046128) true = box27658_13_gram172_right := by decide +kernel

private def box27658_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram172_left.bind (run row27658Orientation.signs 32 0xb182b172813282b1b781b2818271b72121b8b296b184925381328471b621827095405310b296b284b184b19382738173807392539053b6436132b281437152714271507140715321327021707310))).map Grid.toRows)
private def box27658_13_gram173_run0 : Option (Grid 12) := box27658_13_gram173_run0Rows.map Grid.ofRows
private theorem box27658_13_gram173_run0_eq : (box27658_13_gram172_left.bind (run row27658Orientation.signs 32 0xb182b172813282b1b781b2818271b72121b8b296b184925381328471b621827095405310b296b284b184b19382738173807392539053b6436132b281437152714271507140715321327021707310)) = box27658_13_gram173_run0 := by decide +kernel

private def box27658_13_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram173_run0.bind (run row27658Orientation.signs 7 0xb182b172813282b1b781b2818271))).map Grid.toRows)
private def box27658_13_gram173_run32 : Option (Grid 12) := box27658_13_gram173_run32Rows.map Grid.ofRows
private theorem box27658_13_gram173_run32_eq : (box27658_13_gram173_run0.bind (run row27658Orientation.signs 7 0xb182b172813282b1b781b2818271)) = box27658_13_gram173_run32 := by decide +kernel

private theorem box27658_13_gram173_run : box27658_13_gram172_left.bind (run row27658Orientation.signs 39 0xb182b172813282b1b781b2818271b72121b8b296b184925381328471b621827095405310b296b284b184b19382738173807392539053b6436132b281437152714271507140715321327021707310) = box27658_13_gram173_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0xb182b172813282b1b781b2818271b72121b8b296b184925381328471b621827095405310b296b284b184b19382738173807392539053b6436132b281437152714271507140715321327021707310 box27658_13_gram173_run0_eq (box27658_13_gram173_run32_eq)

def box27658_13_gram173 : Tree 12 := .close 39 0xb182b172813282b1b781b2818271b72121b8b296b184925381328471b621827095405310b296b284b184b19382738173807392539053b6436132b281437152714271507140715321327021707310
private theorem box27658_13_gram173_checked : box27658_13_gram173.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram172_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram173_run (by decide +kernel)

private def box27658_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram172_right.bind (run row27658Orientation.signs 32 0x21b8b2969265b1848174925384b2b48265bab296b593b683b321954086b9b296b284b184b19392539053b6428132b281847153418621987082704270435098409740954081306497b296807392539053b6436472863276326132437182715271427180715071407142703270217097407310))).map Grid.toRows)
private def box27658_13_gram174_run0 : Option (Grid 12) := box27658_13_gram174_run0Rows.map Grid.ofRows
private theorem box27658_13_gram174_run0_eq : (box27658_13_gram172_right.bind (run row27658Orientation.signs 32 0x21b8b2969265b1848174925384b2b48265bab296b593b683b321954086b9b296b284b184b19392539053b6428132b281847153418621987082704270435098409740954081306497b296807392539053b6436472863276326132437182715271427180715071407142703270217097407310)) = box27658_13_gram174_run0 := by decide +kernel

private def box27658_13_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram174_run0.bind (run row27658Orientation.signs 25 0x21b8b2969265b1848174925384b2b48265bab296b593b683b321954086b9b296b284b184b19392539053b6428132b2818471))).map Grid.toRows)
private def box27658_13_gram174_run32 : Option (Grid 12) := box27658_13_gram174_run32Rows.map Grid.ofRows
private theorem box27658_13_gram174_run32_eq : (box27658_13_gram174_run0.bind (run row27658Orientation.signs 25 0x21b8b2969265b1848174925384b2b48265bab296b593b683b321954086b9b296b284b184b19392539053b6428132b2818471)) = box27658_13_gram174_run32 := by decide +kernel

private theorem box27658_13_gram174_run : box27658_13_gram172_right.bind (run row27658Orientation.signs 57 0x21b8b2969265b1848174925384b2b48265bab296b593b683b321954086b9b296b284b184b19392539053b6428132b281847153418621987082704270435098409740954081306497b296807392539053b6436472863276326132437182715271427180715071407142703270217097407310) = box27658_13_gram174_run32 :=
  run_from_eq row27658Orientation.signs 32 25 0x21b8b2969265b1848174925384b2b48265bab296b593b683b321954086b9b296b284b184b19392539053b6428132b281847153418621987082704270435098409740954081306497b296807392539053b6436472863276326132437182715271427180715071407142703270217097407310 box27658_13_gram174_run0_eq (box27658_13_gram174_run32_eq)

def box27658_13_gram174 : Tree 12 := .close 57 0x21b8b2969265b1848174925384b2b48265bab296b593b683b321954086b9b296b284b184b19392539053b6428132b281847153418621987082704270435098409740954081306497b296807392539053b6436472863276326132437182715271427180715071407142703270217097407310
private theorem box27658_13_gram174_checked : box27658_13_gram174.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram172_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram174_run (by decide +kernel)

def box27658_13_gram172 : Tree 12 := .split 28 0x9174b193974090539540b3849053534143509540905350715341954091405074b28380728471547143718271527150714071425121707310 0 7 (108425094046128) box27658_13_gram173 box27658_13_gram174
private theorem box27658_13_gram172_checked : box27658_13_gram172.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram166_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram172_run box27658_13_gram172_left_eq box27658_13_gram172_right_eq box27658_13_gram173_checked box27658_13_gram174_checked

def box27658_13_gram166 : Tree 12 := .split 10 0xb384975340314350954021304371507132707310 1 7 (-76916731102028) box27658_13_gram167 box27658_13_gram172
private theorem box27658_13_gram166_checked : box27658_13_gram166.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram158_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram166_run box27658_13_gram166_left_eq box27658_13_gram166_right_eq box27658_13_gram167_checked box27658_13_gram172_checked

def box27658_13_gram158 : Tree 12 := .split 1 0x5471 0 7 (103042240583208) box27658_13_gram159 box27658_13_gram166
theorem box27658_13_gram158_checked : box27658_13_gram158.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram136_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram158_run box27658_13_gram158_left_eq box27658_13_gram158_right_eq box27658_13_gram159_checked box27658_13_gram166_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
