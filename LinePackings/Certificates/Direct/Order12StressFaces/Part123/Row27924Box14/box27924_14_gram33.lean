module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.Bounds

/-! # Gram checks for row 27924 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram17_right.bind (run row27924Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27924_14_gram33_run0 : Option (Grid 12) := box27924_14_gram33_run0Rows.map Grid.ofRows
private theorem box27924_14_gram33_run0_eq : (box27924_14_gram17_right.bind (run row27924Orientation.signs 2 0x43755471)) = box27924_14_gram33_run0 := by decide +kernel

private theorem box27924_14_gram33_run : box27924_14_gram17_right.bind (run row27924Orientation.signs 2 0x43755471) = box27924_14_gram33_run0 :=
  box27924_14_gram33_run0_eq

private def box27924_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram33_run0 0 0 3 7 (47153308326108) false).map Grid.toRows)
private def box27924_14_gram33_left : Option (Grid 12) := box27924_14_gram33_leftRows.map Grid.ofRows
private theorem box27924_14_gram33_left_eq : splitChild? row27924Orientation.signs box27924_14_gram33_run0 0 0 3 7 (47153308326108) false = box27924_14_gram33_left := by decide +kernel

private def box27924_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram33_run0 0 0 3 7 (47153308326108) true).map Grid.toRows)
private def box27924_14_gram33_right : Option (Grid 12) := box27924_14_gram33_rightRows.map Grid.ofRows
private theorem box27924_14_gram33_right_eq : splitChild? row27924Orientation.signs box27924_14_gram33_run0 0 0 3 7 (47153308326108) true = box27924_14_gram33_right := by decide +kernel

private def box27924_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram33_left.bind (run row27924Orientation.signs 5 0x928791b39783b173b753))).map Grid.toRows)
private def box27924_14_gram34_run0 : Option (Grid 12) := box27924_14_gram34_run0Rows.map Grid.ofRows
private theorem box27924_14_gram34_run0_eq : (box27924_14_gram33_left.bind (run row27924Orientation.signs 5 0x928791b39783b173b753)) = box27924_14_gram34_run0 := by decide +kernel

private theorem box27924_14_gram34_run : box27924_14_gram33_left.bind (run row27924Orientation.signs 5 0x928791b39783b173b753) = box27924_14_gram34_run0 :=
  box27924_14_gram34_run0_eq

private def box27924_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram34_run0 0 0 1 7 (-81235828734905) false).map Grid.toRows)
private def box27924_14_gram34_left : Option (Grid 12) := box27924_14_gram34_leftRows.map Grid.ofRows
private theorem box27924_14_gram34_left_eq : splitChild? row27924Orientation.signs box27924_14_gram34_run0 0 0 1 7 (-81235828734905) false = box27924_14_gram34_left := by decide +kernel

private def box27924_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram34_run0 0 0 1 7 (-81235828734905) true).map Grid.toRows)
private def box27924_14_gram34_right : Option (Grid 12) := box27924_14_gram34_rightRows.map Grid.ofRows
private theorem box27924_14_gram34_right_eq : splitChild? row27924Orientation.signs box27924_14_gram34_run0 0 0 1 7 (-81235828734905) true = box27924_14_gram34_right := by decide +kernel

private def box27924_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram34_left.bind (run row27924Orientation.signs 9 0x9781917397815341a0414031917354714371))).map Grid.toRows)
private def box27924_14_gram35_run0 : Option (Grid 12) := box27924_14_gram35_run0Rows.map Grid.ofRows
private theorem box27924_14_gram35_run0_eq : (box27924_14_gram34_left.bind (run row27924Orientation.signs 9 0x9781917397815341a0414031917354714371)) = box27924_14_gram35_run0 := by decide +kernel

private theorem box27924_14_gram35_run : box27924_14_gram34_left.bind (run row27924Orientation.signs 9 0x9781917397815341a0414031917354714371) = box27924_14_gram35_run0 :=
  box27924_14_gram35_run0_eq

private def box27924_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram35_run0 0 0 3 7 (37965835292409) false).map Grid.toRows)
private def box27924_14_gram35_left : Option (Grid 12) := box27924_14_gram35_leftRows.map Grid.ofRows
private theorem box27924_14_gram35_left_eq : splitChild? row27924Orientation.signs box27924_14_gram35_run0 0 0 3 7 (37965835292409) false = box27924_14_gram35_left := by decide +kernel

private def box27924_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram35_run0 0 0 3 7 (37965835292409) true).map Grid.toRows)
private def box27924_14_gram35_right : Option (Grid 12) := box27924_14_gram35_rightRows.map Grid.ofRows
private theorem box27924_14_gram35_right_eq : splitChild? row27924Orientation.signs box27924_14_gram35_run0 0 0 3 7 (37965835292409) true = box27924_14_gram35_right := by decide +kernel

private def box27924_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram35_left.bind (run row27924Orientation.signs 32 0x907292a19781a190219021a9a2b692b6b2a6a174a793b2739173ba53b753a253a0729652a35292a197419541962194a0a190a740a540b397a2b6a17465b3a793b273b753a253a072a35263526152ba40a740a540b397a2b6b475ba8465b3a793b873b273b073b753a253a072a3526352a291a09197819471b4516350a540b897b397a2b6b475ba8465b3a793b873b2739273b1739173b75365b260b2a3526352a0526052a291a0919781b897b397a2b6b475ba84a584a574a793b873b2739273527391732173b073b7536372a78197818571504140313270b397b475b175a18497839083857384739173817380735073b75343717031))).map Grid.toRows)
private def box27924_14_gram36_run0 : Option (Grid 12) := box27924_14_gram36_run0Rows.map Grid.ofRows
private theorem box27924_14_gram36_run0_eq : (box27924_14_gram35_left.bind (run row27924Orientation.signs 32 0x907292a19781a190219021a9a2b692b6b2a6a174a793b2739173ba53b753a253a0729652a35292a197419541962194a0a190a740a540b397a2b6a17465b3a793b273b753a253a072a35263526152ba40a740a540b397a2b6b475ba8465b3a793b873b273b073b753a253a072a3526352a291a09197819471b4516350a540b897b397a2b6b475ba8465b3a793b873b2739273b1739173b75365b260b2a3526352a0526052a291a0919781b897b397a2b6b475ba84a584a574a793b873b2739273527391732173b073b7536372a78197818571504140313270b397b475b175a18497839083857384739173817380735073b75343717031)) = box27924_14_gram36_run0 := by decide +kernel

private def box27924_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram36_run0.bind (run row27924Orientation.signs 32 0x907292a19781a190219021a9a2b692b6b2a6a174a793b2739173ba53b753a253a0729652a35292a197419541962194a0a190a740a540b397a2b6a17465b3a793b273b753a253a072a35263526152ba40a740a540b397a2b6b475ba8465b3a793b873b273b073b753a253a072a3526352a291a09197819471b4516350a540b897b397a2b6b475ba8465b3a793b873b2739273b1739173b75365b260b2a3526352a0526052a291a0919781b897b397a2b6b475ba84a584))).map Grid.toRows)
private def box27924_14_gram36_run32 : Option (Grid 12) := box27924_14_gram36_run32Rows.map Grid.ofRows
private theorem box27924_14_gram36_run32_eq : (box27924_14_gram36_run0.bind (run row27924Orientation.signs 32 0x907292a19781a190219021a9a2b692b6b2a6a174a793b2739173ba53b753a253a0729652a35292a197419541962194a0a190a740a540b397a2b6a17465b3a793b273b753a253a072a35263526152ba40a740a540b397a2b6b475ba8465b3a793b873b273b073b753a253a072a3526352a291a09197819471b4516350a540b897b397a2b6b475ba8465b3a793b873b2739273b1739173b75365b260b2a3526352a0526052a291a0919781b897b397a2b6b475ba84a584)) = box27924_14_gram36_run32 := by decide +kernel

private def box27924_14_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram36_run32.bind (run row27924Orientation.signs 32 0x907292a19781a190219021a9a2b692b6b2a6a174a793b2739173ba53b753a253a0729652a35292a197419541962194a0a190a740a540b397a2b6a17465b3a793b273b753a253a072a35263526152ba40a740a540b397a2b6b475ba8465b3a793b873b273b073b753a253a072a3526352a291a0919781))).map Grid.toRows)
private def box27924_14_gram36_run64 : Option (Grid 12) := box27924_14_gram36_run64Rows.map Grid.ofRows
private theorem box27924_14_gram36_run64_eq : (box27924_14_gram36_run32.bind (run row27924Orientation.signs 32 0x907292a19781a190219021a9a2b692b6b2a6a174a793b2739173ba53b753a253a0729652a35292a197419541962194a0a190a740a540b397a2b6a17465b3a793b273b753a253a072a35263526152ba40a740a540b397a2b6b475ba8465b3a793b873b273b073b753a253a072a3526352a291a0919781)) = box27924_14_gram36_run64 := by decide +kernel

private def box27924_14_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram36_run64.bind (run row27924Orientation.signs 27 0x907292a19781a190219021a9a2b692b6b2a6a174a793b2739173ba53b753a253a0729652a35292a197419541962194a0a190a740a540))).map Grid.toRows)
private def box27924_14_gram36_run96 : Option (Grid 12) := box27924_14_gram36_run96Rows.map Grid.ofRows
private theorem box27924_14_gram36_run96_eq : (box27924_14_gram36_run64.bind (run row27924Orientation.signs 27 0x907292a19781a190219021a9a2b692b6b2a6a174a793b2739173ba53b753a253a0729652a35292a197419541962194a0a190a740a540)) = box27924_14_gram36_run96 := by decide +kernel

private theorem box27924_14_gram36_run : box27924_14_gram35_left.bind (run row27924Orientation.signs 123 0x907292a19781a190219021a9a2b692b6b2a6a174a793b2739173ba53b753a253a0729652a35292a197419541962194a0a190a740a540b397a2b6a17465b3a793b273b753a253a072a35263526152ba40a740a540b397a2b6b475ba8465b3a793b873b273b073b753a253a072a3526352a291a09197819471b4516350a540b897b397a2b6b475ba8465b3a793b873b2739273b1739173b75365b260b2a3526352a0526052a291a0919781b897b397a2b6b475ba84a584a574a793b873b2739273527391732173b073b7536372a78197818571504140313270b397b475b175a18497839083857384739173817380735073b75343717031) = box27924_14_gram36_run96 :=
  run_from_eq row27924Orientation.signs 32 91 0x907292a19781a190219021a9a2b692b6b2a6a174a793b2739173ba53b753a253a0729652a35292a197419541962194a0a190a740a540b397a2b6a17465b3a793b273b753a253a072a35263526152ba40a740a540b397a2b6b475ba8465b3a793b873b273b073b753a253a072a3526352a291a09197819471b4516350a540b897b397a2b6b475ba8465b3a793b873b2739273b1739173b75365b260b2a3526352a0526052a291a0919781b897b397a2b6b475ba84a584a574a793b873b2739273527391732173b073b7536372a78197818571504140313270b397b475b175a18497839083857384739173817380735073b75343717031 box27924_14_gram36_run0_eq (run_from_eq row27924Orientation.signs 32 59 0x907292a19781a190219021a9a2b692b6b2a6a174a793b2739173ba53b753a253a0729652a35292a197419541962194a0a190a740a540b397a2b6a17465b3a793b273b753a253a072a35263526152ba40a740a540b397a2b6b475ba8465b3a793b873b273b073b753a253a072a3526352a291a09197819471b4516350a540b897b397a2b6b475ba8465b3a793b873b2739273b1739173b75365b260b2a3526352a0526052a291a0919781b897b397a2b6b475ba84a584 box27924_14_gram36_run32_eq (run_from_eq row27924Orientation.signs 32 27 0x907292a19781a190219021a9a2b692b6b2a6a174a793b2739173ba53b753a253a0729652a35292a197419541962194a0a190a740a540b397a2b6a17465b3a793b273b753a253a072a35263526152ba40a740a540b397a2b6b475ba8465b3a793b873b273b073b753a253a072a3526352a291a0919781 box27924_14_gram36_run64_eq (box27924_14_gram36_run96_eq)))

def box27924_14_gram36 : Tree 12 := .close 123 0x907292a19781a190219021a9a2b692b6b2a6a174a793b2739173ba53b753a253a0729652a35292a197419541962194a0a190a740a540b397a2b6a17465b3a793b273b753a253a072a35263526152ba40a740a540b397a2b6b475ba8465b3a793b873b273b073b753a253a072a3526352a291a09197819471b4516350a540b897b397a2b6b475ba8465b3a793b873b2739273b1739173b75365b260b2a3526352a0526052a291a0919781b897b397a2b6b475ba84a584a574a793b873b2739273527391732173b073b7536372a78197818571504140313270b397b475b175a18497839083857384739173817380735073b75343717031
private theorem box27924_14_gram36_checked : box27924_14_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram36_run (by decide +kernel)

private def box27924_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram35_right.bind (run row27924Orientation.signs 29 0x21a9a2b6ba74a174a793a352a2b6b475ba84a574a793b873b273927352732173b753847153413270b897b397b475a38497838173b75343717031))).map Grid.toRows)
private def box27924_14_gram37_run0 : Option (Grid 12) := box27924_14_gram37_run0Rows.map Grid.ofRows
private theorem box27924_14_gram37_run0_eq : (box27924_14_gram35_right.bind (run row27924Orientation.signs 29 0x21a9a2b6ba74a174a793a352a2b6b475ba84a574a793b873b273927352732173b753847153413270b897b397b475a38497838173b75343717031)) = box27924_14_gram37_run0 := by decide +kernel

private theorem box27924_14_gram37_run : box27924_14_gram35_right.bind (run row27924Orientation.signs 29 0x21a9a2b6ba74a174a793a352a2b6b475ba84a574a793b873b273927352732173b753847153413270b897b397b475a38497838173b75343717031) = box27924_14_gram37_run0 :=
  box27924_14_gram37_run0_eq

def box27924_14_gram37 : Tree 12 := .close 29 0x21a9a2b6ba74a174a793a352a2b6b475ba84a574a793b873b273927352732173b753847153413270b897b397b475a38497838173b75343717031
private theorem box27924_14_gram37_checked : box27924_14_gram37.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram37_run (by decide +kernel)

def box27924_14_gram35 : Tree 12 := .split 9 0x9781917397815341a0414031917354714371 3 7 (37965835292409) box27924_14_gram36 box27924_14_gram37
private theorem box27924_14_gram35_checked : box27924_14_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram35_run box27924_14_gram35_left_eq box27924_14_gram35_right_eq box27924_14_gram36_checked box27924_14_gram37_checked

private def box27924_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram34_right.bind (run row27924Orientation.signs 7 0x97815341a0414031917354714371))).map Grid.toRows)
private def box27924_14_gram38_run0 : Option (Grid 12) := box27924_14_gram38_run0Rows.map Grid.ofRows
private theorem box27924_14_gram38_run0_eq : (box27924_14_gram34_right.bind (run row27924Orientation.signs 7 0x97815341a0414031917354714371)) = box27924_14_gram38_run0 := by decide +kernel

private theorem box27924_14_gram38_run : box27924_14_gram34_right.bind (run row27924Orientation.signs 7 0x97815341a0414031917354714371) = box27924_14_gram38_run0 :=
  box27924_14_gram38_run0_eq

private def box27924_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram38_run0 0 0 3 7 (37965835292409) false).map Grid.toRows)
private def box27924_14_gram38_left : Option (Grid 12) := box27924_14_gram38_leftRows.map Grid.ofRows
private theorem box27924_14_gram38_left_eq : splitChild? row27924Orientation.signs box27924_14_gram38_run0 0 0 3 7 (37965835292409) false = box27924_14_gram38_left := by decide +kernel

private def box27924_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram38_run0 0 0 3 7 (37965835292409) true).map Grid.toRows)
private def box27924_14_gram38_right : Option (Grid 12) := box27924_14_gram38_rightRows.map Grid.ofRows
private theorem box27924_14_gram38_right_eq : splitChild? row27924Orientation.signs box27924_14_gram38_run0 0 0 3 7 (37965835292409) true = box27924_14_gram38_right := by decide +kernel

private def box27924_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram38_left.bind (run row27924Orientation.signs 32 0xa721a1902190a72021a9a2b692b6b2a6ba74a174a793b273b753a253a072a352a791a291a0919621219061a9b397a2b661b5b475ba84a584a184a574a793b8738573b27392735273b17391732173b753a7919781857184718541a34153413270b897b397b4759783918381739073b75343717031))).map Grid.toRows)
private def box27924_14_gram39_run0 : Option (Grid 12) := box27924_14_gram39_run0Rows.map Grid.ofRows
private theorem box27924_14_gram39_run0_eq : (box27924_14_gram38_left.bind (run row27924Orientation.signs 32 0xa721a1902190a72021a9a2b692b6b2a6ba74a174a793b273b753a253a072a352a791a291a0919621219061a9b397a2b661b5b475ba84a584a184a574a793b8738573b27392735273b17391732173b753a7919781857184718541a34153413270b897b397b4759783918381739073b75343717031)) = box27924_14_gram39_run0 := by decide +kernel

private def box27924_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram39_run0.bind (run row27924Orientation.signs 26 0xa721a1902190a72021a9a2b692b6b2a6ba74a174a793b273b753a253a072a352a791a291a0919621219061a9b397a2b661b5b475))).map Grid.toRows)
private def box27924_14_gram39_run32 : Option (Grid 12) := box27924_14_gram39_run32Rows.map Grid.ofRows
private theorem box27924_14_gram39_run32_eq : (box27924_14_gram39_run0.bind (run row27924Orientation.signs 26 0xa721a1902190a72021a9a2b692b6b2a6ba74a174a793b273b753a253a072a352a791a291a0919621219061a9b397a2b661b5b475)) = box27924_14_gram39_run32 := by decide +kernel

private theorem box27924_14_gram39_run : box27924_14_gram38_left.bind (run row27924Orientation.signs 58 0xa721a1902190a72021a9a2b692b6b2a6ba74a174a793b273b753a253a072a352a791a291a0919621219061a9b397a2b661b5b475ba84a584a184a574a793b8738573b27392735273b17391732173b753a7919781857184718541a34153413270b897b397b4759783918381739073b75343717031) = box27924_14_gram39_run32 :=
  run_from_eq row27924Orientation.signs 32 26 0xa721a1902190a72021a9a2b692b6b2a6ba74a174a793b273b753a253a072a352a791a291a0919621219061a9b397a2b661b5b475ba84a584a184a574a793b8738573b27392735273b17391732173b753a7919781857184718541a34153413270b897b397b4759783918381739073b75343717031 box27924_14_gram39_run0_eq (box27924_14_gram39_run32_eq)

def box27924_14_gram39 : Tree 12 := .close 58 0xa721a1902190a72021a9a2b692b6b2a6ba74a174a793b273b753a253a072a352a791a291a0919621219061a9b397a2b661b5b475ba84a584a184a574a793b8738573b27392735273b17391732173b753a7919781857184718541a34153413270b897b397b4759783918381739073b75343717031
private theorem box27924_14_gram39_checked : box27924_14_gram39.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram39_run (by decide +kernel)

private def box27924_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram38_right.bind (run row27924Orientation.signs 32 0x21a9a2b6ba74a174a793b273b753a352a291b397a2b6b475ba84a184a574a793b873b2739273527391732173b7533270b897b397b475a38497838473b75343717031))).map Grid.toRows)
private def box27924_14_gram40_run0 : Option (Grid 12) := box27924_14_gram40_run0Rows.map Grid.ofRows
private theorem box27924_14_gram40_run0_eq : (box27924_14_gram38_right.bind (run row27924Orientation.signs 32 0x21a9a2b6ba74a174a793b273b753a352a291b397a2b6b475ba84a184a574a793b873b2739273527391732173b7533270b897b397b475a38497838473b75343717031)) = box27924_14_gram40_run0 := by decide +kernel

private def box27924_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram40_run0.bind (run row27924Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box27924_14_gram40_run32 : Option (Grid 12) := box27924_14_gram40_run32Rows.map Grid.ofRows
private theorem box27924_14_gram40_run32_eq : (box27924_14_gram40_run0.bind (run row27924Orientation.signs 1 0x21a9)) = box27924_14_gram40_run32 := by decide +kernel

private theorem box27924_14_gram40_run : box27924_14_gram38_right.bind (run row27924Orientation.signs 33 0x21a9a2b6ba74a174a793b273b753a352a291b397a2b6b475ba84a184a574a793b873b2739273527391732173b7533270b897b397b475a38497838473b75343717031) = box27924_14_gram40_run32 :=
  run_from_eq row27924Orientation.signs 32 1 0x21a9a2b6ba74a174a793b273b753a352a291b397a2b6b475ba84a184a574a793b873b2739273527391732173b7533270b897b397b475a38497838473b75343717031 box27924_14_gram40_run0_eq (box27924_14_gram40_run32_eq)

def box27924_14_gram40 : Tree 12 := .close 33 0x21a9a2b6ba74a174a793b273b753a352a291b397a2b6b475ba84a184a574a793b873b2739273527391732173b7533270b897b397b475a38497838473b75343717031
private theorem box27924_14_gram40_checked : box27924_14_gram40.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram40_run (by decide +kernel)

def box27924_14_gram38 : Tree 12 := .split 7 0x97815341a0414031917354714371 3 7 (37965835292409) box27924_14_gram39 box27924_14_gram40
private theorem box27924_14_gram38_checked : box27924_14_gram38.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram38_run box27924_14_gram38_left_eq box27924_14_gram38_right_eq box27924_14_gram39_checked box27924_14_gram40_checked

def box27924_14_gram34 : Tree 12 := .split 5 0x928791b39783b173b753 1 7 (-81235828734905) box27924_14_gram35 box27924_14_gram38
private theorem box27924_14_gram34_checked : box27924_14_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram34_run box27924_14_gram34_left_eq box27924_14_gram34_right_eq box27924_14_gram35_checked box27924_14_gram38_checked

private def box27924_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram33_right.bind (run row27924Orientation.signs 5 0x92838273327097837031))).map Grid.toRows)
private def box27924_14_gram41_run0 : Option (Grid 12) := box27924_14_gram41_run0Rows.map Grid.ofRows
private theorem box27924_14_gram41_run0_eq : (box27924_14_gram33_right.bind (run row27924Orientation.signs 5 0x92838273327097837031)) = box27924_14_gram41_run0 := by decide +kernel

private theorem box27924_14_gram41_run : box27924_14_gram33_right.bind (run row27924Orientation.signs 5 0x92838273327097837031) = box27924_14_gram41_run0 :=
  box27924_14_gram41_run0_eq

private def box27924_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram41_run0 0 0 1 7 (-81235828734905) false).map Grid.toRows)
private def box27924_14_gram41_left : Option (Grid 12) := box27924_14_gram41_leftRows.map Grid.ofRows
private theorem box27924_14_gram41_left_eq : splitChild? row27924Orientation.signs box27924_14_gram41_run0 0 0 1 7 (-81235828734905) false = box27924_14_gram41_left := by decide +kernel

private def box27924_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram41_run0 0 0 1 7 (-81235828734905) true).map Grid.toRows)
private def box27924_14_gram41_right : Option (Grid 12) := box27924_14_gram41_rightRows.map Grid.ofRows
private theorem box27924_14_gram41_right_eq : splitChild? row27924Orientation.signs box27924_14_gram41_run0 0 0 1 7 (-81235828734905) true = box27924_14_gram41_right := by decide +kernel

private def box27924_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram41_left.bind (run row27924Orientation.signs 9 0x84715341a0414031b8978173b75354714371))).map Grid.toRows)
private def box27924_14_gram42_run0 : Option (Grid 12) := box27924_14_gram42_run0Rows.map Grid.ofRows
private theorem box27924_14_gram42_run0_eq : (box27924_14_gram41_left.bind (run row27924Orientation.signs 9 0x84715341a0414031b8978173b75354714371)) = box27924_14_gram42_run0 := by decide +kernel

private theorem box27924_14_gram42_run : box27924_14_gram41_left.bind (run row27924Orientation.signs 9 0x84715341a0414031b8978173b75354714371) = box27924_14_gram42_run0 :=
  box27924_14_gram42_run0_eq

private def box27924_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram42_run0 0 0 3 7 (56340781359807) false).map Grid.toRows)
private def box27924_14_gram42_left : Option (Grid 12) := box27924_14_gram42_leftRows.map Grid.ofRows
private theorem box27924_14_gram42_left_eq : splitChild? row27924Orientation.signs box27924_14_gram42_run0 0 0 3 7 (56340781359807) false = box27924_14_gram42_left := by decide +kernel

private def box27924_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram42_run0 0 0 3 7 (56340781359807) true).map Grid.toRows)
private def box27924_14_gram42_right : Option (Grid 12) := box27924_14_gram42_rightRows.map Grid.ofRows
private theorem box27924_14_gram42_right_eq : splitChild? row27924Orientation.signs box27924_14_gram42_run0 0 0 3 7 (56340781359807) true = box27924_14_gram42_right := by decide +kernel

private def box27924_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram42_left.bind (run row27924Orientation.signs 32 0x90a2a092a07292a1a291a091921021a9a2b6ba84a084a174b873b273927391732173b753a791a281847153413270b397b475a184978390839173817321738073b75343717031))).map Grid.toRows)
private def box27924_14_gram43_run0 : Option (Grid 12) := box27924_14_gram43_run0Rows.map Grid.ofRows
private theorem box27924_14_gram43_run0_eq : (box27924_14_gram42_left.bind (run row27924Orientation.signs 32 0x90a2a092a07292a1a291a091921021a9a2b6ba84a084a174b873b273927391732173b753a791a281847153413270b397b475a184978390839173817321738073b75343717031)) = box27924_14_gram43_run0 := by decide +kernel

private def box27924_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram43_run0.bind (run row27924Orientation.signs 3 0x90a2a092a072))).map Grid.toRows)
private def box27924_14_gram43_run32 : Option (Grid 12) := box27924_14_gram43_run32Rows.map Grid.ofRows
private theorem box27924_14_gram43_run32_eq : (box27924_14_gram43_run0.bind (run row27924Orientation.signs 3 0x90a2a092a072)) = box27924_14_gram43_run32 := by decide +kernel

private theorem box27924_14_gram43_run : box27924_14_gram42_left.bind (run row27924Orientation.signs 35 0x90a2a092a07292a1a291a091921021a9a2b6ba84a084a174b873b273927391732173b753a791a281847153413270b397b475a184978390839173817321738073b75343717031) = box27924_14_gram43_run32 :=
  run_from_eq row27924Orientation.signs 32 3 0x90a2a092a07292a1a291a091921021a9a2b6ba84a084a174b873b273927391732173b753a791a281847153413270b397b475a184978390839173817321738073b75343717031 box27924_14_gram43_run0_eq (box27924_14_gram43_run32_eq)

def box27924_14_gram43 : Tree 12 := .close 35 0x90a2a092a07292a1a291a091921021a9a2b6ba84a084a174b873b273927391732173b753a791a281847153413270b397b475a184978390839173817321738073b75343717031
private theorem box27924_14_gram43_checked : box27924_14_gram43.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram43_run (by decide +kernel)

private def box27924_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram42_right.bind (run row27924Orientation.signs 32 0x7231321021a9a2b6ba84a174b873b273b753a891a791a291b397b475a184a174927391732173b753a791847153413270b397a184978391738173b753437132717031))).map Grid.toRows)
private def box27924_14_gram44_run0 : Option (Grid 12) := box27924_14_gram44_run0Rows.map Grid.ofRows
private theorem box27924_14_gram44_run0_eq : (box27924_14_gram42_right.bind (run row27924Orientation.signs 32 0x7231321021a9a2b6ba84a174b873b273b753a891a791a291b397b475a184a174927391732173b753a791847153413270b397a184978391738173b753437132717031)) = box27924_14_gram44_run0 := by decide +kernel

private def box27924_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram44_run0.bind (run row27924Orientation.signs 1 0x7231))).map Grid.toRows)
private def box27924_14_gram44_run32 : Option (Grid 12) := box27924_14_gram44_run32Rows.map Grid.ofRows
private theorem box27924_14_gram44_run32_eq : (box27924_14_gram44_run0.bind (run row27924Orientation.signs 1 0x7231)) = box27924_14_gram44_run32 := by decide +kernel

private theorem box27924_14_gram44_run : box27924_14_gram42_right.bind (run row27924Orientation.signs 33 0x7231321021a9a2b6ba84a174b873b273b753a891a791a291b397b475a184a174927391732173b753a791847153413270b397a184978391738173b753437132717031) = box27924_14_gram44_run32 :=
  run_from_eq row27924Orientation.signs 32 1 0x7231321021a9a2b6ba84a174b873b273b753a891a791a291b397b475a184a174927391732173b753a791847153413270b397a184978391738173b753437132717031 box27924_14_gram44_run0_eq (box27924_14_gram44_run32_eq)

def box27924_14_gram44 : Tree 12 := .close 33 0x7231321021a9a2b6ba84a174b873b273b753a891a791a291b397b475a184a174927391732173b753a791847153413270b397a184978391738173b753437132717031
private theorem box27924_14_gram44_checked : box27924_14_gram44.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram44_run (by decide +kernel)

def box27924_14_gram42 : Tree 12 := .split 9 0x84715341a0414031b8978173b75354714371 3 7 (56340781359807) box27924_14_gram43 box27924_14_gram44
private theorem box27924_14_gram42_checked : box27924_14_gram42.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram42_run box27924_14_gram42_left_eq box27924_14_gram42_right_eq box27924_14_gram43_checked box27924_14_gram44_checked

private def box27924_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram41_right.bind (run row27924Orientation.signs 8 0xb897a784847153418173b75354714371))).map Grid.toRows)
private def box27924_14_gram45_run0 : Option (Grid 12) := box27924_14_gram45_run0Rows.map Grid.ofRows
private theorem box27924_14_gram45_run0_eq : (box27924_14_gram41_right.bind (run row27924Orientation.signs 8 0xb897a784847153418173b75354714371)) = box27924_14_gram45_run0 := by decide +kernel

private theorem box27924_14_gram45_run : box27924_14_gram41_right.bind (run row27924Orientation.signs 8 0xb897a784847153418173b75354714371) = box27924_14_gram45_run0 :=
  box27924_14_gram45_run0_eq

private def box27924_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram45_run0 0 0 3 7 (56340781359807) false).map Grid.toRows)
private def box27924_14_gram45_left : Option (Grid 12) := box27924_14_gram45_leftRows.map Grid.ofRows
private theorem box27924_14_gram45_left_eq : splitChild? row27924Orientation.signs box27924_14_gram45_run0 0 0 3 7 (56340781359807) false = box27924_14_gram45_left := by decide +kernel

private def box27924_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram45_run0 0 0 3 7 (56340781359807) true).map Grid.toRows)
private def box27924_14_gram45_right : Option (Grid 12) := box27924_14_gram45_rightRows.map Grid.ofRows
private theorem box27924_14_gram45_right_eq : splitChild? row27924Orientation.signs box27924_14_gram45_run0 0 0 3 7 (56340781359807) true = box27924_14_gram45_right := by decide +kernel

private def box27924_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram45_left.bind (run row27924Orientation.signs 32 0x21a8a2b6ba74a174a793b273b753a352a281b397a2b6b475ba84a574a793b873b273827352732173b753a791847153413270b397b475a384a184978391738173b75343717031))).map Grid.toRows)
private def box27924_14_gram46_run0 : Option (Grid 12) := box27924_14_gram46_run0Rows.map Grid.ofRows
private theorem box27924_14_gram46_run0_eq : (box27924_14_gram45_left.bind (run row27924Orientation.signs 32 0x21a8a2b6ba74a174a793b273b753a352a281b397a2b6b475ba84a574a793b873b273827352732173b753a791847153413270b397b475a384a184978391738173b75343717031)) = box27924_14_gram46_run0 := by decide +kernel

private def box27924_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram46_run0.bind (run row27924Orientation.signs 3 0x21a8a2b6ba74))).map Grid.toRows)
private def box27924_14_gram46_run32 : Option (Grid 12) := box27924_14_gram46_run32Rows.map Grid.ofRows
private theorem box27924_14_gram46_run32_eq : (box27924_14_gram46_run0.bind (run row27924Orientation.signs 3 0x21a8a2b6ba74)) = box27924_14_gram46_run32 := by decide +kernel

private theorem box27924_14_gram46_run : box27924_14_gram45_left.bind (run row27924Orientation.signs 35 0x21a8a2b6ba74a174a793b273b753a352a281b397a2b6b475ba84a574a793b873b273827352732173b753a791847153413270b397b475a384a184978391738173b75343717031) = box27924_14_gram46_run32 :=
  run_from_eq row27924Orientation.signs 32 3 0x21a8a2b6ba74a174a793b273b753a352a281b397a2b6b475ba84a574a793b873b273827352732173b753a791847153413270b397b475a384a184978391738173b75343717031 box27924_14_gram46_run0_eq (box27924_14_gram46_run32_eq)

def box27924_14_gram46 : Tree 12 := .close 35 0x21a8a2b6ba74a174a793b273b753a352a281b397a2b6b475ba84a574a793b873b273827352732173b753a791847153413270b397b475a384a184978391738173b75343717031
private theorem box27924_14_gram46_checked : box27924_14_gram46.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram46_run (by decide +kernel)

private def box27924_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram45_right.bind (run row27924Orientation.signs 32 0xb2a6a274a793b273ba53ba62a352a391a291427142312190321021a9b397a2b692b6b2a696a5ba74a574a174a793b273b753a352a391a291b397a2b6b475ba84a184a574a174b8739573b2739273527391732173b753a791847153413270b397b475a18497839083917381738073b75343717031))).map Grid.toRows)
private def box27924_14_gram47_run0 : Option (Grid 12) := box27924_14_gram47_run0Rows.map Grid.ofRows
private theorem box27924_14_gram47_run0_eq : (box27924_14_gram45_right.bind (run row27924Orientation.signs 32 0xb2a6a274a793b273ba53ba62a352a391a291427142312190321021a9b397a2b692b6b2a696a5ba74a574a174a793b273b753a352a391a291b397a2b6b475ba84a184a574a174b8739573b2739273527391732173b753a791847153413270b397b475a18497839083917381738073b75343717031)) = box27924_14_gram47_run0 := by decide +kernel

private def box27924_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram47_run0.bind (run row27924Orientation.signs 26 0xb2a6a274a793b273ba53ba62a352a391a291427142312190321021a9b397a2b692b6b2a696a5ba74a574a174a793b273b753a352))).map Grid.toRows)
private def box27924_14_gram47_run32 : Option (Grid 12) := box27924_14_gram47_run32Rows.map Grid.ofRows
private theorem box27924_14_gram47_run32_eq : (box27924_14_gram47_run0.bind (run row27924Orientation.signs 26 0xb2a6a274a793b273ba53ba62a352a391a291427142312190321021a9b397a2b692b6b2a696a5ba74a574a174a793b273b753a352)) = box27924_14_gram47_run32 := by decide +kernel

private theorem box27924_14_gram47_run : box27924_14_gram45_right.bind (run row27924Orientation.signs 58 0xb2a6a274a793b273ba53ba62a352a391a291427142312190321021a9b397a2b692b6b2a696a5ba74a574a174a793b273b753a352a391a291b397a2b6b475ba84a184a574a174b8739573b2739273527391732173b753a791847153413270b397b475a18497839083917381738073b75343717031) = box27924_14_gram47_run32 :=
  run_from_eq row27924Orientation.signs 32 26 0xb2a6a274a793b273ba53ba62a352a391a291427142312190321021a9b397a2b692b6b2a696a5ba74a574a174a793b273b753a352a391a291b397a2b6b475ba84a184a574a174b8739573b2739273527391732173b753a791847153413270b397b475a18497839083917381738073b75343717031 box27924_14_gram47_run0_eq (box27924_14_gram47_run32_eq)

def box27924_14_gram47 : Tree 12 := .close 58 0xb2a6a274a793b273ba53ba62a352a391a291427142312190321021a9b397a2b692b6b2a696a5ba74a574a174a793b273b753a352a391a291b397a2b6b475ba84a184a574a174b8739573b2739273527391732173b753a791847153413270b397b475a18497839083917381738073b75343717031
private theorem box27924_14_gram47_checked : box27924_14_gram47.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram47_run (by decide +kernel)

def box27924_14_gram45 : Tree 12 := .split 8 0xb897a784847153418173b75354714371 3 7 (56340781359807) box27924_14_gram46 box27924_14_gram47
private theorem box27924_14_gram45_checked : box27924_14_gram45.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram45_run box27924_14_gram45_left_eq box27924_14_gram45_right_eq box27924_14_gram46_checked box27924_14_gram47_checked

def box27924_14_gram41 : Tree 12 := .split 5 0x92838273327097837031 1 7 (-81235828734905) box27924_14_gram42 box27924_14_gram45
private theorem box27924_14_gram41_checked : box27924_14_gram41.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram41_run box27924_14_gram41_left_eq box27924_14_gram41_right_eq box27924_14_gram42_checked box27924_14_gram45_checked

def box27924_14_gram33 : Tree 12 := .split 2 0x43755471 3 7 (47153308326108) box27924_14_gram34 box27924_14_gram41
theorem box27924_14_gram33_checked : box27924_14_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram33_run box27924_14_gram33_left_eq box27924_14_gram33_right_eq box27924_14_gram34_checked box27924_14_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
