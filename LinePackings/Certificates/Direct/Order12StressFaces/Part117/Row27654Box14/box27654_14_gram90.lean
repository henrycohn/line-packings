module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14.Bounds

/-! # Gram checks for row 27654 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram0_right.bind (run row27654Orientation.signs 3 0xb074a4515470))).map Grid.toRows)
private def box27654_14_gram90_run0 : Option (Grid 12) := box27654_14_gram90_run0Rows.map Grid.ofRows
private theorem box27654_14_gram90_run0_eq : (box27654_14_gram0_right.bind (run row27654Orientation.signs 3 0xb074a4515470)) = box27654_14_gram90_run0 := by decide +kernel

private theorem box27654_14_gram90_run : box27654_14_gram0_right.bind (run row27654Orientation.signs 3 0xb074a4515470) = box27654_14_gram90_run0 :=
  box27654_14_gram90_run0_eq

private def box27654_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram90_run0 0 0 1 7 (-86272823499610) false).map Grid.toRows)
private def box27654_14_gram90_left : Option (Grid 12) := box27654_14_gram90_leftRows.map Grid.ofRows
private theorem box27654_14_gram90_left_eq : splitChild? row27654Orientation.signs box27654_14_gram90_run0 0 0 1 7 (-86272823499610) false = box27654_14_gram90_left := by decide +kernel

private def box27654_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram90_run0 0 0 1 7 (-86272823499610) true).map Grid.toRows)
private def box27654_14_gram90_right : Option (Grid 12) := box27654_14_gram90_rightRows.map Grid.ofRows
private theorem box27654_14_gram90_right_eq : splitChild? row27654Orientation.signs box27654_14_gram90_run0 0 0 1 7 (-86272823499610) true = box27654_14_gram90_right := by decide +kernel

private def box27654_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram90_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_14_gram91_run0 : Option (Grid 12) := box27654_14_gram91_run0Rows.map Grid.ofRows
private theorem box27654_14_gram91_run0_eq : (box27654_14_gram90_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_14_gram91_run0 := by decide +kernel

private theorem box27654_14_gram91_run : box27654_14_gram90_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_14_gram91_run0 :=
  box27654_14_gram91_run0_eq

def box27654_14_gram91 : Tree 12 := .close 1 0x7210
private theorem box27654_14_gram91_checked : box27654_14_gram91.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram91_run (by decide +kernel)

private def box27654_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram90_right.bind (run row27654Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27654_14_gram92_run0 : Option (Grid 12) := box27654_14_gram92_run0Rows.map Grid.ofRows
private theorem box27654_14_gram92_run0_eq : (box27654_14_gram90_right.bind (run row27654Orientation.signs 1 0xb174)) = box27654_14_gram92_run0 := by decide +kernel

private theorem box27654_14_gram92_run : box27654_14_gram90_right.bind (run row27654Orientation.signs 1 0xb174) = box27654_14_gram92_run0 :=
  box27654_14_gram92_run0_eq

private def box27654_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram92_run0 0 0 0 7 (159544316350623) false).map Grid.toRows)
private def box27654_14_gram92_left : Option (Grid 12) := box27654_14_gram92_leftRows.map Grid.ofRows
private theorem box27654_14_gram92_left_eq : splitChild? row27654Orientation.signs box27654_14_gram92_run0 0 0 0 7 (159544316350623) false = box27654_14_gram92_left := by decide +kernel

private def box27654_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram92_run0 0 0 0 7 (159544316350623) true).map Grid.toRows)
private def box27654_14_gram92_right : Option (Grid 12) := box27654_14_gram92_rightRows.map Grid.ofRows
private theorem box27654_14_gram92_right_eq : splitChild? row27654Orientation.signs box27654_14_gram92_run0 0 0 0 7 (159544316350623) true = box27654_14_gram92_right := by decide +kernel

private theorem box27654_14_gram93_run : box27654_14_gram92_left.bind (run row27654Orientation.signs 0 0x0) = box27654_14_gram92_left :=
  run_from_zero row27654Orientation.signs 0 box27654_14_gram92_left

private def box27654_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram92_left 0 0 1 7 (-59612337319120) false).map Grid.toRows)
private def box27654_14_gram93_left : Option (Grid 12) := box27654_14_gram93_leftRows.map Grid.ofRows
private theorem box27654_14_gram93_left_eq : splitChild? row27654Orientation.signs box27654_14_gram92_left 0 0 1 7 (-59612337319120) false = box27654_14_gram93_left := by decide +kernel

private def box27654_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram92_left 0 0 1 7 (-59612337319120) true).map Grid.toRows)
private def box27654_14_gram93_right : Option (Grid 12) := box27654_14_gram93_rightRows.map Grid.ofRows
private theorem box27654_14_gram93_right_eq : splitChild? row27654Orientation.signs box27654_14_gram92_left 0 0 1 7 (-59612337319120) true = box27654_14_gram93_right := by decide +kernel

private def box27654_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram93_left.bind (run row27654Orientation.signs 3 0x954054715071))).map Grid.toRows)
private def box27654_14_gram94_run0 : Option (Grid 12) := box27654_14_gram94_run0Rows.map Grid.ofRows
private theorem box27654_14_gram94_run0_eq : (box27654_14_gram93_left.bind (run row27654Orientation.signs 3 0x954054715071)) = box27654_14_gram94_run0 := by decide +kernel

private theorem box27654_14_gram94_run : box27654_14_gram93_left.bind (run row27654Orientation.signs 3 0x954054715071) = box27654_14_gram94_run0 :=
  box27654_14_gram94_run0_eq

private def box27654_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram94_run0 0 0 0 7 (139814819722735) false).map Grid.toRows)
private def box27654_14_gram94_left : Option (Grid 12) := box27654_14_gram94_leftRows.map Grid.ofRows
private theorem box27654_14_gram94_left_eq : splitChild? row27654Orientation.signs box27654_14_gram94_run0 0 0 0 7 (139814819722735) false = box27654_14_gram94_left := by decide +kernel

private def box27654_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram94_run0 0 0 0 7 (139814819722735) true).map Grid.toRows)
private def box27654_14_gram94_right : Option (Grid 12) := box27654_14_gram94_rightRows.map Grid.ofRows
private theorem box27654_14_gram94_right_eq : splitChild? row27654Orientation.signs box27654_14_gram94_run0 0 0 0 7 (139814819722735) true = box27654_14_gram94_right := by decide +kernel

private def box27654_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram94_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_14_gram95_run0 : Option (Grid 12) := box27654_14_gram95_run0Rows.map Grid.ofRows
private theorem box27654_14_gram95_run0_eq : (box27654_14_gram94_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_14_gram95_run0 := by decide +kernel

private theorem box27654_14_gram95_run : box27654_14_gram94_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_14_gram95_run0 :=
  box27654_14_gram95_run0_eq

private def box27654_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram95_run0 0 0 1 7 (-72942580409365) false).map Grid.toRows)
private def box27654_14_gram95_left : Option (Grid 12) := box27654_14_gram95_leftRows.map Grid.ofRows
private theorem box27654_14_gram95_left_eq : splitChild? row27654Orientation.signs box27654_14_gram95_run0 0 0 1 7 (-72942580409365) false = box27654_14_gram95_left := by decide +kernel

private def box27654_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_14_gram95_run0 0 0 1 7 (-72942580409365) true).map Grid.toRows)
private def box27654_14_gram95_right : Option (Grid 12) := box27654_14_gram95_rightRows.map Grid.ofRows
private theorem box27654_14_gram95_right_eq : splitChild? row27654Orientation.signs box27654_14_gram95_run0 0 0 1 7 (-72942580409365) true = box27654_14_gram95_right := by decide +kernel

private def box27654_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram95_left.bind (run row27654Orientation.signs 32 0x80b4b0a4a094849390538053a4515341a490a17043509540431095ba85ba84ba40a9a095a875a475a175a7b4a0b48593b983905387b1a871a751a451b341a490b170a170984095ba85baa095a175a7b4a0b4b0a48493b98390539852a871b071a751a451b32184b0a490b270a1709250b94085b7b0a5a0958475b175a175a7b4a0b4843287b18571b071a451b9a0a490b170a150b540954085b742b7b287b0a5a095b175a0b49253905387b1a451b170a150b5409540b0a5a0959053954090538590435032509540547150718721327021707310))).map Grid.toRows)
private def box27654_14_gram96_run0 : Option (Grid 12) := box27654_14_gram96_run0Rows.map Grid.ofRows
private theorem box27654_14_gram96_run0_eq : (box27654_14_gram95_left.bind (run row27654Orientation.signs 32 0x80b4b0a4a094849390538053a4515341a490a17043509540431095ba85ba84ba40a9a095a875a475a175a7b4a0b48593b983905387b1a871a751a451b341a490b170a170984095ba85baa095a175a7b4a0b4b0a48493b98390539852a871b071a751a451b32184b0a490b270a1709250b94085b7b0a5a0958475b175a175a7b4a0b4843287b18571b071a451b9a0a490b170a150b540954085b742b7b287b0a5a095b175a0b49253905387b1a451b170a150b5409540b0a5a0959053954090538590435032509540547150718721327021707310)) = box27654_14_gram96_run0 := by decide +kernel

private def box27654_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram96_run0.bind (run row27654Orientation.signs 32 0x80b4b0a4a094849390538053a4515341a490a17043509540431095ba85ba84ba40a9a095a875a475a175a7b4a0b48593b983905387b1a871a751a451b341a490b170a170984095ba85baa095a175a7b4a0b4b0a48493b98390539852a871b071a751a451b32184b0a490b270a1709250b94085b7b0a5a0958475b175a175a7b4a0b4843287b18571b071a451b9a0a490b170a150))).map Grid.toRows)
private def box27654_14_gram96_run32 : Option (Grid 12) := box27654_14_gram96_run32Rows.map Grid.ofRows
private theorem box27654_14_gram96_run32_eq : (box27654_14_gram96_run0.bind (run row27654Orientation.signs 32 0x80b4b0a4a094849390538053a4515341a490a17043509540431095ba85ba84ba40a9a095a875a475a175a7b4a0b48593b983905387b1a871a751a451b341a490b170a170984095ba85baa095a175a7b4a0b4b0a48493b98390539852a871b071a751a451b32184b0a490b270a1709250b94085b7b0a5a0958475b175a175a7b4a0b4843287b18571b071a451b9a0a490b170a150)) = box27654_14_gram96_run32 := by decide +kernel

private def box27654_14_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram96_run32.bind (run row27654Orientation.signs 32 0x80b4b0a4a094849390538053a4515341a490a17043509540431095ba85ba84ba40a9a095a875a475a175a7b4a0b48593b983905387b1a871a751a451b341a490b170a170984095ba85baa095a175a7b4a0b4b0a4))).map Grid.toRows)
private def box27654_14_gram96_run64 : Option (Grid 12) := box27654_14_gram96_run64Rows.map Grid.ofRows
private theorem box27654_14_gram96_run64_eq : (box27654_14_gram96_run32.bind (run row27654Orientation.signs 32 0x80b4b0a4a094849390538053a4515341a490a17043509540431095ba85ba84ba40a9a095a875a475a175a7b4a0b48593b983905387b1a871a751a451b341a490b170a170984095ba85baa095a175a7b4a0b4b0a4)) = box27654_14_gram96_run64 := by decide +kernel

private def box27654_14_gram96_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram96_run64.bind (run row27654Orientation.signs 10 0x80b4b0a4a094849390538053a4515341a490a170))).map Grid.toRows)
private def box27654_14_gram96_run96 : Option (Grid 12) := box27654_14_gram96_run96Rows.map Grid.ofRows
private theorem box27654_14_gram96_run96_eq : (box27654_14_gram96_run64.bind (run row27654Orientation.signs 10 0x80b4b0a4a094849390538053a4515341a490a170)) = box27654_14_gram96_run96 := by decide +kernel

private theorem box27654_14_gram96_run : box27654_14_gram95_left.bind (run row27654Orientation.signs 106 0x80b4b0a4a094849390538053a4515341a490a17043509540431095ba85ba84ba40a9a095a875a475a175a7b4a0b48593b983905387b1a871a751a451b341a490b170a170984095ba85baa095a175a7b4a0b4b0a48493b98390539852a871b071a751a451b32184b0a490b270a1709250b94085b7b0a5a0958475b175a175a7b4a0b4843287b18571b071a451b9a0a490b170a150b540954085b742b7b287b0a5a095b175a0b49253905387b1a451b170a150b5409540b0a5a0959053954090538590435032509540547150718721327021707310) = box27654_14_gram96_run96 :=
  run_from_eq row27654Orientation.signs 32 74 0x80b4b0a4a094849390538053a4515341a490a17043509540431095ba85ba84ba40a9a095a875a475a175a7b4a0b48593b983905387b1a871a751a451b341a490b170a170984095ba85baa095a175a7b4a0b4b0a48493b98390539852a871b071a751a451b32184b0a490b270a1709250b94085b7b0a5a0958475b175a175a7b4a0b4843287b18571b071a451b9a0a490b170a150b540954085b742b7b287b0a5a095b175a0b49253905387b1a451b170a150b5409540b0a5a0959053954090538590435032509540547150718721327021707310 box27654_14_gram96_run0_eq (run_from_eq row27654Orientation.signs 32 42 0x80b4b0a4a094849390538053a4515341a490a17043509540431095ba85ba84ba40a9a095a875a475a175a7b4a0b48593b983905387b1a871a751a451b341a490b170a170984095ba85baa095a175a7b4a0b4b0a48493b98390539852a871b071a751a451b32184b0a490b270a1709250b94085b7b0a5a0958475b175a175a7b4a0b4843287b18571b071a451b9a0a490b170a150 box27654_14_gram96_run32_eq (run_from_eq row27654Orientation.signs 32 10 0x80b4b0a4a094849390538053a4515341a490a17043509540431095ba85ba84ba40a9a095a875a475a175a7b4a0b48593b983905387b1a871a751a451b341a490b170a170984095ba85baa095a175a7b4a0b4b0a4 box27654_14_gram96_run64_eq (box27654_14_gram96_run96_eq)))

def box27654_14_gram96 : Tree 12 := .close 106 0x80b4b0a4a094849390538053a4515341a490a17043509540431095ba85ba84ba40a9a095a875a475a175a7b4a0b48593b983905387b1a871a751a451b341a490b170a170984095ba85baa095a175a7b4a0b4b0a48493b98390539852a871b071a751a451b32184b0a490b270a1709250b94085b7b0a5a0958475b175a175a7b4a0b4843287b18571b071a451b9a0a490b170a150b540954085b742b7b287b0a5a095b175a0b49253905387b1a451b170a150b5409540b0a5a0959053954090538590435032509540547150718721327021707310
private theorem box27654_14_gram96_checked : box27654_14_gram96.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box27654_14_gram96_run (by decide +kernel)

private def box27654_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram95_right.bind (run row27654Orientation.signs 3 0x417551745471))).map Grid.toRows)
private def box27654_14_gram97_run0 : Option (Grid 12) := box27654_14_gram97_run0Rows.map Grid.ofRows
private theorem box27654_14_gram97_run0_eq : (box27654_14_gram95_right.bind (run row27654Orientation.signs 3 0x417551745471)) = box27654_14_gram97_run0 := by decide +kernel

private theorem box27654_14_gram97_run : box27654_14_gram95_right.bind (run row27654Orientation.signs 3 0x417551745471) = box27654_14_gram97_run0 :=
  box27654_14_gram97_run0_eq

def box27654_14_gram97 : Tree 12 := .close 3 0x417551745471
private theorem box27654_14_gram97_checked : box27654_14_gram97.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram97_run (by decide +kernel)

def box27654_14_gram95 : Tree 12 := .split 1 0x8072 1 7 (-72942580409365) box27654_14_gram96 box27654_14_gram97
private theorem box27654_14_gram95_checked : box27654_14_gram95.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram94_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram95_run box27654_14_gram95_left_eq box27654_14_gram95_right_eq box27654_14_gram96_checked box27654_14_gram97_checked

private def box27654_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram94_right.bind (run row27654Orientation.signs 15 0xa475a7b4a754a751a490a170a450a095a0b4b07471549053507140715470))).map Grid.toRows)
private def box27654_14_gram98_run0 : Option (Grid 12) := box27654_14_gram98_run0Rows.map Grid.ofRows
private theorem box27654_14_gram98_run0_eq : (box27654_14_gram94_right.bind (run row27654Orientation.signs 15 0xa475a7b4a754a751a490a170a450a095a0b4b07471549053507140715470)) = box27654_14_gram98_run0 := by decide +kernel

private theorem box27654_14_gram98_run : box27654_14_gram94_right.bind (run row27654Orientation.signs 15 0xa475a7b4a754a751a490a170a450a095a0b4b07471549053507140715470) = box27654_14_gram98_run0 :=
  box27654_14_gram98_run0_eq

def box27654_14_gram98 : Tree 12 := .close 15 0xa475a7b4a754a751a490a170a450a095a0b4b07471549053507140715470
private theorem box27654_14_gram98_checked : box27654_14_gram98.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram94_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram98_run (by decide +kernel)

def box27654_14_gram94 : Tree 12 := .split 3 0x954054715071 0 7 (139814819722735) box27654_14_gram95 box27654_14_gram98
private theorem box27654_14_gram94_checked : box27654_14_gram94.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram94_run box27654_14_gram94_left_eq box27654_14_gram94_right_eq box27654_14_gram95_checked box27654_14_gram98_checked

private def box27654_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram93_right.bind (run row27654Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27654_14_gram99_run0 : Option (Grid 12) := box27654_14_gram99_run0Rows.map Grid.ofRows
private theorem box27654_14_gram99_run0_eq : (box27654_14_gram93_right.bind (run row27654Orientation.signs 1 0x7541)) = box27654_14_gram99_run0 := by decide +kernel

private theorem box27654_14_gram99_run : box27654_14_gram93_right.bind (run row27654Orientation.signs 1 0x7541) = box27654_14_gram99_run0 :=
  box27654_14_gram99_run0_eq

def box27654_14_gram99 : Tree 12 := .close 1 0x7541
private theorem box27654_14_gram99_checked : box27654_14_gram99.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram99_run (by decide +kernel)

def box27654_14_gram93 : Tree 12 := .split 0 0x0 1 7 (-59612337319120) box27654_14_gram94 box27654_14_gram99
private theorem box27654_14_gram93_checked : box27654_14_gram93.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box27654_14_gram93_run box27654_14_gram93_left_eq box27654_14_gram93_right_eq box27654_14_gram94_checked box27654_14_gram99_checked

private def box27654_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_14_gram92_right.bind (run row27654Orientation.signs 1 0x5470))).map Grid.toRows)
private def box27654_14_gram100_run0 : Option (Grid 12) := box27654_14_gram100_run0Rows.map Grid.ofRows
private theorem box27654_14_gram100_run0_eq : (box27654_14_gram92_right.bind (run row27654Orientation.signs 1 0x5470)) = box27654_14_gram100_run0 := by decide +kernel

private theorem box27654_14_gram100_run : box27654_14_gram92_right.bind (run row27654Orientation.signs 1 0x5470) = box27654_14_gram100_run0 :=
  box27654_14_gram100_run0_eq

def box27654_14_gram100 : Tree 12 := .close 1 0x5470
private theorem box27654_14_gram100_checked : box27654_14_gram100.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram92_right = true :=
  Tree.checkToFrom_close_eq box27654_14_gram100_run (by decide +kernel)

def box27654_14_gram92 : Tree 12 := .split 1 0xb174 0 7 (159544316350623) box27654_14_gram93 box27654_14_gram100
private theorem box27654_14_gram92_checked : box27654_14_gram92.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram90_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram92_run box27654_14_gram92_left_eq box27654_14_gram92_right_eq box27654_14_gram93_checked box27654_14_gram100_checked

def box27654_14_gram90 : Tree 12 := .split 3 0xb074a4515470 1 7 (-86272823499610) box27654_14_gram91 box27654_14_gram92
theorem box27654_14_gram90_checked : box27654_14_gram90.checkToFrom row27654Orientation.signs (fun _ => false) box27654_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_14_gram90_run box27654_14_gram90_left_eq box27654_14_gram90_right_eq box27654_14_gram91_checked box27654_14_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
