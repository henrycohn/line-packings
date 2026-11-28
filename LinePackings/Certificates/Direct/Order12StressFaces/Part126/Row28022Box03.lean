module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box28022_3_start : Option (Grid 12) := box28022_3_startRows.map Grid.ofRows
private theorem box28022_3_start_eq : (some (angleStart row28022Pattern row28022Cuts (204896190859312, 205265626766245))) = box28022_3_start := by decide +kernel

private def box28022_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_start.bind (run row28022Orientation.signs 10 0x609292612160634054a3a153a043609286918640))).map Grid.toRows)
private def box28022_3_gram0_run0 : Option (Grid 12) := box28022_3_gram0_run0Rows.map Grid.ofRows
private theorem box28022_3_gram0_run0_eq : (box28022_3_start.bind (run row28022Orientation.signs 10 0x609292612160634054a3a153a043609286918640)) = box28022_3_gram0_run0 := by decide +kernel

private theorem box28022_3_gram0_run : box28022_3_start.bind (run row28022Orientation.signs 10 0x609292612160634054a3a153a043609286918640) = box28022_3_gram0_run0 :=
  box28022_3_gram0_run0_eq

private def box28022_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_3_gram0_run0 0 0 3 11 (-111046945961444) false).map Grid.toRows)
private def box28022_3_gram0_left : Option (Grid 12) := box28022_3_gram0_leftRows.map Grid.ofRows
private theorem box28022_3_gram0_left_eq : splitChild? row28022Orientation.signs box28022_3_gram0_run0 0 0 3 11 (-111046945961444) false = box28022_3_gram0_left := by decide +kernel

private def box28022_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_3_gram0_run0 0 0 3 11 (-111046945961444) true).map Grid.toRows)
private def box28022_3_gram0_right : Option (Grid 12) := box28022_3_gram0_rightRows.map Grid.ofRows
private theorem box28022_3_gram0_right_eq : splitChild? row28022Orientation.signs box28022_3_gram0_run0 0 0 3 11 (-111046945961444) true = box28022_3_gram0_right := by decide +kernel

private theorem box28022_3_gram1_run : box28022_3_gram0_left.bind (run row28022Orientation.signs 0 0x0) = box28022_3_gram0_left :=
  run_from_zero row28022Orientation.signs 0 box28022_3_gram0_left

private def box28022_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_3_gram0_left 0 0 1 11 (79694674503039) false).map Grid.toRows)
private def box28022_3_gram1_left : Option (Grid 12) := box28022_3_gram1_leftRows.map Grid.ofRows
private theorem box28022_3_gram1_left_eq : splitChild? row28022Orientation.signs box28022_3_gram0_left 0 0 1 11 (79694674503039) false = box28022_3_gram1_left := by decide +kernel

private def box28022_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_3_gram0_left 0 0 1 11 (79694674503039) true).map Grid.toRows)
private def box28022_3_gram1_right : Option (Grid 12) := box28022_3_gram1_rightRows.map Grid.ofRows
private theorem box28022_3_gram1_right_eq : splitChild? row28022Orientation.signs box28022_3_gram0_left 0 0 1 11 (79694674503039) true = box28022_3_gram1_right := by decide +kernel

private def box28022_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_gram1_left.bind (run row28022Orientation.signs 14 0x9281926182612190926061846084849381939183908398b186b1b691))).map Grid.toRows)
private def box28022_3_gram2_run0 : Option (Grid 12) := box28022_3_gram2_run0Rows.map Grid.ofRows
private theorem box28022_3_gram2_run0_eq : (box28022_3_gram1_left.bind (run row28022Orientation.signs 14 0x9281926182612190926061846084849381939183908398b186b1b691)) = box28022_3_gram2_run0 := by decide +kernel

private theorem box28022_3_gram2_run : box28022_3_gram1_left.bind (run row28022Orientation.signs 14 0x9281926182612190926061846084849381939183908398b186b1b691) = box28022_3_gram2_run0 :=
  box28022_3_gram2_run0_eq

def box28022_3_gram2 : Tree 12 := .close 14 0x9281926182612190926061846084849381939183908398b186b1b691
private theorem box28022_3_gram2_checked : box28022_3_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_3_gram2_run (by decide +kernel)

private def box28022_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_gram1_right.bind (run row28022Orientation.signs 8 0x6091b195b04395b1b195b493b381b051))).map Grid.toRows)
private def box28022_3_gram3_run0 : Option (Grid 12) := box28022_3_gram3_run0Rows.map Grid.ofRows
private theorem box28022_3_gram3_run0_eq : (box28022_3_gram1_right.bind (run row28022Orientation.signs 8 0x6091b195b04395b1b195b493b381b051)) = box28022_3_gram3_run0 := by decide +kernel

private theorem box28022_3_gram3_run : box28022_3_gram1_right.bind (run row28022Orientation.signs 8 0x6091b195b04395b1b195b493b381b051) = box28022_3_gram3_run0 :=
  box28022_3_gram3_run0_eq

private def box28022_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_3_gram3_run0 0 0 3 11 (-145304984642480) false).map Grid.toRows)
private def box28022_3_gram3_left : Option (Grid 12) := box28022_3_gram3_leftRows.map Grid.ofRows
private theorem box28022_3_gram3_left_eq : splitChild? row28022Orientation.signs box28022_3_gram3_run0 0 0 3 11 (-145304984642480) false = box28022_3_gram3_left := by decide +kernel

private def box28022_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_3_gram3_run0 0 0 3 11 (-145304984642480) true).map Grid.toRows)
private def box28022_3_gram3_right : Option (Grid 12) := box28022_3_gram3_rightRows.map Grid.ofRows
private theorem box28022_3_gram3_right_eq : splitChild? row28022Orientation.signs box28022_3_gram3_run0 0 0 3 11 (-145304984642480) true = box28022_3_gram3_right := by decide +kernel

private def box28022_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_3_gram4_run0 : Option (Grid 12) := box28022_3_gram4_run0Rows.map Grid.ofRows
private theorem box28022_3_gram4_run0_eq : (box28022_3_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_3_gram4_run0 := by decide +kernel

private theorem box28022_3_gram4_run : box28022_3_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_3_gram4_run0 :=
  box28022_3_gram4_run0_eq

def box28022_3_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_3_gram4_checked : box28022_3_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_3_gram4_run (by decide +kernel)

private def box28022_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_gram3_right.bind (run row28022Orientation.signs 32 0xa921a2902190a920a287a964a893a05382915091926195b02190a940a640943061846084a9648493819391839083a053b0438691509195b0a64098b3b493b083b04350b19261b4902160))).map Grid.toRows)
private def box28022_3_gram5_run0 : Option (Grid 12) := box28022_3_gram5_run0Rows.map Grid.ofRows
private theorem box28022_3_gram5_run0_eq : (box28022_3_gram3_right.bind (run row28022Orientation.signs 32 0xa921a2902190a920a287a964a893a05382915091926195b02190a940a640943061846084a9648493819391839083a053b0438691509195b0a64098b3b493b083b04350b19261b4902160)) = box28022_3_gram5_run0 := by decide +kernel

private def box28022_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_gram5_run0.bind (run row28022Orientation.signs 5 0xa921a2902190a920a287))).map Grid.toRows)
private def box28022_3_gram5_run32 : Option (Grid 12) := box28022_3_gram5_run32Rows.map Grid.ofRows
private theorem box28022_3_gram5_run32_eq : (box28022_3_gram5_run0.bind (run row28022Orientation.signs 5 0xa921a2902190a920a287)) = box28022_3_gram5_run32 := by decide +kernel

private theorem box28022_3_gram5_run : box28022_3_gram3_right.bind (run row28022Orientation.signs 37 0xa921a2902190a920a287a964a893a05382915091926195b02190a940a640943061846084a9648493819391839083a053b0438691509195b0a64098b3b493b083b04350b19261b4902160) = box28022_3_gram5_run32 :=
  run_from_eq row28022Orientation.signs 32 5 0xa921a2902190a920a287a964a893a05382915091926195b02190a940a640943061846084a9648493819391839083a053b0438691509195b0a64098b3b493b083b04350b19261b4902160 box28022_3_gram5_run0_eq (box28022_3_gram5_run32_eq)

def box28022_3_gram5 : Tree 12 := .close 37 0xa921a2902190a920a287a964a893a05382915091926195b02190a940a640943061846084a9648493819391839083a053b0438691509195b0a64098b3b493b083b04350b19261b4902160
private theorem box28022_3_gram5_checked : box28022_3_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box28022_3_gram5_run (by decide +kernel)

def box28022_3_gram3 : Tree 12 := .split 8 0x6091b195b04395b1b195b493b381b051 3 11 (-145304984642480) box28022_3_gram4 box28022_3_gram5
private theorem box28022_3_gram3_checked : box28022_3_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_3_gram3_run box28022_3_gram3_left_eq box28022_3_gram3_right_eq box28022_3_gram4_checked box28022_3_gram5_checked

def box28022_3_gram1 : Tree 12 := .split 0 0x0 1 11 (79694674503039) box28022_3_gram2 box28022_3_gram3
private theorem box28022_3_gram1_checked : box28022_3_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_3_gram1_run box28022_3_gram1_left_eq box28022_3_gram1_right_eq box28022_3_gram2_checked box28022_3_gram3_checked

private theorem box28022_3_gram6_run : box28022_3_gram0_right.bind (run row28022Orientation.signs 0 0x0) = box28022_3_gram0_right :=
  run_from_zero row28022Orientation.signs 0 box28022_3_gram0_right

private def box28022_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_3_gram0_right 0 0 1 11 (79903704787205) false).map Grid.toRows)
private def box28022_3_gram6_left : Option (Grid 12) := box28022_3_gram6_leftRows.map Grid.ofRows
private theorem box28022_3_gram6_left_eq : splitChild? row28022Orientation.signs box28022_3_gram0_right 0 0 1 11 (79903704787205) false = box28022_3_gram6_left := by decide +kernel

private def box28022_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_3_gram0_right 0 0 1 11 (79903704787205) true).map Grid.toRows)
private def box28022_3_gram6_right : Option (Grid 12) := box28022_3_gram6_rightRows.map Grid.ofRows
private theorem box28022_3_gram6_right_eq : splitChild? row28022Orientation.signs box28022_3_gram0_right 0 0 1 11 (79903704787205) true = box28022_3_gram6_right := by decide +kernel

private def box28022_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1))).map Grid.toRows)
private def box28022_3_gram7_run0 : Option (Grid 12) := box28022_3_gram7_run0Rows.map Grid.ofRows
private theorem box28022_3_gram7_run0_eq : (box28022_3_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1)) = box28022_3_gram7_run0 := by decide +kernel

private theorem box28022_3_gram7_run : box28022_3_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1) = box28022_3_gram7_run0 :=
  box28022_3_gram7_run0_eq

def box28022_3_gram7 : Tree 12 := .close 2 0xb98398b1
private theorem box28022_3_gram7_checked : box28022_3_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_3_gram7_run (by decide +kernel)

private def box28022_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_gram6_right.bind (run row28022Orientation.signs 8 0xb691b091b451b19595b1b19595b1b195))).map Grid.toRows)
private def box28022_3_gram8_run0 : Option (Grid 12) := box28022_3_gram8_run0Rows.map Grid.ofRows
private theorem box28022_3_gram8_run0_eq : (box28022_3_gram6_right.bind (run row28022Orientation.signs 8 0xb691b091b451b19595b1b19595b1b195)) = box28022_3_gram8_run0 := by decide +kernel

private theorem box28022_3_gram8_run : box28022_3_gram6_right.bind (run row28022Orientation.signs 8 0xb691b091b451b19595b1b19595b1b195) = box28022_3_gram8_run0 :=
  box28022_3_gram8_run0_eq

private def box28022_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_3_gram8_run0 0 0 3 11 (-63937605559043) false).map Grid.toRows)
private def box28022_3_gram8_left : Option (Grid 12) := box28022_3_gram8_leftRows.map Grid.ofRows
private theorem box28022_3_gram8_left_eq : splitChild? row28022Orientation.signs box28022_3_gram8_run0 0 0 3 11 (-63937605559043) false = box28022_3_gram8_left := by decide +kernel

private def box28022_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_3_gram8_run0 0 0 3 11 (-63937605559043) true).map Grid.toRows)
private def box28022_3_gram8_right : Option (Grid 12) := box28022_3_gram8_rightRows.map Grid.ofRows
private theorem box28022_3_gram8_right_eq : splitChild? row28022Orientation.signs box28022_3_gram8_run0 0 0 3 11 (-63937605559043) true = box28022_3_gram8_right := by decide +kernel

private def box28022_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_gram8_left.bind (run row28022Orientation.signs 1 0xb493))).map Grid.toRows)
private def box28022_3_gram9_run0 : Option (Grid 12) := box28022_3_gram9_run0Rows.map Grid.ofRows
private theorem box28022_3_gram9_run0_eq : (box28022_3_gram8_left.bind (run row28022Orientation.signs 1 0xb493)) = box28022_3_gram9_run0 := by decide +kernel

private theorem box28022_3_gram9_run : box28022_3_gram8_left.bind (run row28022Orientation.signs 1 0xb493) = box28022_3_gram9_run0 :=
  box28022_3_gram9_run0_eq

private def box28022_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_3_gram9_run0 0 0 1 11 (108281489530801) false).map Grid.toRows)
private def box28022_3_gram9_left : Option (Grid 12) := box28022_3_gram9_leftRows.map Grid.ofRows
private theorem box28022_3_gram9_left_eq : splitChild? row28022Orientation.signs box28022_3_gram9_run0 0 0 1 11 (108281489530801) false = box28022_3_gram9_left := by decide +kernel

private def box28022_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_3_gram9_run0 0 0 1 11 (108281489530801) true).map Grid.toRows)
private def box28022_3_gram9_right : Option (Grid 12) := box28022_3_gram9_rightRows.map Grid.ofRows
private theorem box28022_3_gram9_right_eq : splitChild? row28022Orientation.signs box28022_3_gram9_run0 0 0 1 11 (108281489530801) true = box28022_3_gram9_right := by decide +kernel

private def box28022_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_gram9_left.bind (run row28022Orientation.signs 32 0xa287a893a953a29182919261a95195b02190a1b5ba64a964a653b05365915091b4819261b4902160a640943063b460b484939083b04398b195b1b691b091b481b451))).map Grid.toRows)
private def box28022_3_gram10_run0 : Option (Grid 12) := box28022_3_gram10_run0Rows.map Grid.ofRows
private theorem box28022_3_gram10_run0_eq : (box28022_3_gram9_left.bind (run row28022Orientation.signs 32 0xa287a893a953a29182919261a95195b02190a1b5ba64a964a653b05365915091b4819261b4902160a640943063b460b484939083b04398b195b1b691b091b481b451)) = box28022_3_gram10_run0 := by decide +kernel

private def box28022_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_gram10_run0.bind (run row28022Orientation.signs 1 0xa287))).map Grid.toRows)
private def box28022_3_gram10_run32 : Option (Grid 12) := box28022_3_gram10_run32Rows.map Grid.ofRows
private theorem box28022_3_gram10_run32_eq : (box28022_3_gram10_run0.bind (run row28022Orientation.signs 1 0xa287)) = box28022_3_gram10_run32 := by decide +kernel

private theorem box28022_3_gram10_run : box28022_3_gram9_left.bind (run row28022Orientation.signs 33 0xa287a893a953a29182919261a95195b02190a1b5ba64a964a653b05365915091b4819261b4902160a640943063b460b484939083b04398b195b1b691b091b481b451) = box28022_3_gram10_run32 :=
  run_from_eq row28022Orientation.signs 32 1 0xa287a893a953a29182919261a95195b02190a1b5ba64a964a653b05365915091b4819261b4902160a640943063b460b484939083b04398b195b1b691b091b481b451 box28022_3_gram10_run0_eq (box28022_3_gram10_run32_eq)

def box28022_3_gram10 : Tree 12 := .close 33 0xa287a893a953a29182919261a95195b02190a1b5ba64a964a653b05365915091b4819261b4902160a640943063b460b484939083b04398b195b1b691b091b481b451
private theorem box28022_3_gram10_checked : box28022_3_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box28022_3_gram10_run (by decide +kernel)

private def box28022_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a961a1b560b4ba64a964a953a653b6916591a951a651b45195b054b06340b19560b4b49395b165b1b69165916391b09160915091b451943154b091b5b19595b150b1b451b051))).map Grid.toRows)
private def box28022_3_gram11_run0 : Option (Grid 12) := box28022_3_gram11_run0Rows.map Grid.ofRows
private theorem box28022_3_gram11_run0_eq : (box28022_3_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a961a1b560b4ba64a964a953a653b6916591a951a651b45195b054b06340b19560b4b49395b165b1b69165916391b09160915091b451943154b091b5b19595b150b1b451b051)) = box28022_3_gram11_run0 := by decide +kernel

private def box28022_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_gram11_run0.bind (run row28022Orientation.signs 7 0xa062a691a291a091a961a1b560b4))).map Grid.toRows)
private def box28022_3_gram11_run32 : Option (Grid 12) := box28022_3_gram11_run32Rows.map Grid.ofRows
private theorem box28022_3_gram11_run32_eq : (box28022_3_gram11_run0.bind (run row28022Orientation.signs 7 0xa062a691a291a091a961a1b560b4)) = box28022_3_gram11_run32 := by decide +kernel

private theorem box28022_3_gram11_run : box28022_3_gram9_right.bind (run row28022Orientation.signs 39 0xa062a691a291a091a961a1b560b4ba64a964a953a653b6916591a951a651b45195b054b06340b19560b4b49395b165b1b69165916391b09160915091b451943154b091b5b19595b150b1b451b051) = box28022_3_gram11_run32 :=
  run_from_eq row28022Orientation.signs 32 7 0xa062a691a291a091a961a1b560b4ba64a964a953a653b6916591a951a651b45195b054b06340b19560b4b49395b165b1b69165916391b09160915091b451943154b091b5b19595b150b1b451b051 box28022_3_gram11_run0_eq (box28022_3_gram11_run32_eq)

def box28022_3_gram11 : Tree 12 := .close 39 0xa062a691a291a091a961a1b560b4ba64a964a953a653b6916591a951a651b45195b054b06340b19560b4b49395b165b1b69165916391b09160915091b451943154b091b5b19595b150b1b451b051
private theorem box28022_3_gram11_checked : box28022_3_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box28022_3_gram11_run (by decide +kernel)

def box28022_3_gram9 : Tree 12 := .split 1 0xb493 1 11 (108281489530801) box28022_3_gram10 box28022_3_gram11
private theorem box28022_3_gram9_checked : box28022_3_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box28022_3_gram9_run box28022_3_gram9_left_eq box28022_3_gram9_right_eq box28022_3_gram10_checked box28022_3_gram11_checked

private def box28022_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_gram8_right.bind (run row28022Orientation.signs 32 0x7062609176817190713071ba70ba97b873b8b7a8a08771a5a1b4a0b46184a864a8b398b3a6b380b3ba53b0538691b451504154a0a14075ba63b9b398a0b498b3b093b483ba535091))).map Grid.toRows)
private def box28022_3_gram12_run0 : Option (Grid 12) := box28022_3_gram12_run0Rows.map Grid.ofRows
private theorem box28022_3_gram12_run0_eq : (box28022_3_gram8_right.bind (run row28022Orientation.signs 32 0x7062609176817190713071ba70ba97b873b8b7a8a08771a5a1b4a0b46184a864a8b398b3a6b380b3ba53b0538691b451504154a0a14075ba63b9b398a0b498b3b093b483ba535091)) = box28022_3_gram12_run0 := by decide +kernel

private def box28022_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_3_gram12_run0.bind (run row28022Orientation.signs 4 0x7062609176817190))).map Grid.toRows)
private def box28022_3_gram12_run32 : Option (Grid 12) := box28022_3_gram12_run32Rows.map Grid.ofRows
private theorem box28022_3_gram12_run32_eq : (box28022_3_gram12_run0.bind (run row28022Orientation.signs 4 0x7062609176817190)) = box28022_3_gram12_run32 := by decide +kernel

private theorem box28022_3_gram12_run : box28022_3_gram8_right.bind (run row28022Orientation.signs 36 0x7062609176817190713071ba70ba97b873b8b7a8a08771a5a1b4a0b46184a864a8b398b3a6b380b3ba53b0538691b451504154a0a14075ba63b9b398a0b498b3b093b483ba535091) = box28022_3_gram12_run32 :=
  run_from_eq row28022Orientation.signs 32 4 0x7062609176817190713071ba70ba97b873b8b7a8a08771a5a1b4a0b46184a864a8b398b3a6b380b3ba53b0538691b451504154a0a14075ba63b9b398a0b498b3b093b483ba535091 box28022_3_gram12_run0_eq (box28022_3_gram12_run32_eq)

def box28022_3_gram12 : Tree 12 := .close 36 0x7062609176817190713071ba70ba97b873b8b7a8a08771a5a1b4a0b46184a864a8b398b3a6b380b3ba53b0538691b451504154a0a14075ba63b9b398a0b498b3b093b483ba535091
private theorem box28022_3_gram12_checked : box28022_3_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box28022_3_gram12_run (by decide +kernel)

def box28022_3_gram8 : Tree 12 := .split 8 0xb691b091b451b19595b1b19595b1b195 3 11 (-63937605559043) box28022_3_gram9 box28022_3_gram12
private theorem box28022_3_gram8_checked : box28022_3_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box28022_3_gram8_run box28022_3_gram8_left_eq box28022_3_gram8_right_eq box28022_3_gram9_checked box28022_3_gram12_checked

def box28022_3_gram6 : Tree 12 := .split 0 0x0 1 11 (79903704787205) box28022_3_gram7 box28022_3_gram8
private theorem box28022_3_gram6_checked : box28022_3_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_3_gram6_run box28022_3_gram6_left_eq box28022_3_gram6_right_eq box28022_3_gram7_checked box28022_3_gram8_checked

def box28022_3_gram0 : Tree 12 := .split 10 0x609292612160634054a3a153a043609286918640 3 11 (-111046945961444) box28022_3_gram1 box28022_3_gram6
private theorem box28022_3_gram0_checked : box28022_3_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_3_start = true :=
  Tree.checkToFrom_split_eq box28022_3_gram0_run box28022_3_gram0_left_eq box28022_3_gram0_right_eq box28022_3_gram1_checked box28022_3_gram6_checked

def box28022_3 : CoherenceTree 12 := .box box28022_3_gram0

theorem box28022_3_checked : box28022_3.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box28022_3_gram0)
    box28022_3_start_eq box28022_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
