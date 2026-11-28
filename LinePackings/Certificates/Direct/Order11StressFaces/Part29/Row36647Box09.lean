module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram6
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram18
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram43
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram72
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram93
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram105
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram140
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram173
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram182
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram218
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram239
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram258
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram276
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram297
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram314
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram345
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram358
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram393
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram419
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram448
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram455
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram486
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram517
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram551
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram559
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram590
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram613
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram628
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram633
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram654
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram665
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram696
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram707
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.box36647_9_gram724

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36647_9_gram17 : Tree 11 := .split 1 0x21a6 5 6 (72774703502950) box36647_9_gram18 box36647_9_gram43
private theorem box36647_9_gram17_checked : box36647_9_gram17.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram17_run box36647_9_gram17_left_eq box36647_9_gram17_right_eq box36647_9_gram18_checked box36647_9_gram43_checked

def box36647_9_gram5 : Tree 11 := .split 5 0x61949154a49686949564 5 6 (47626367285479) box36647_9_gram6 box36647_9_gram17
private theorem box36647_9_gram5_checked : box36647_9_gram5.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram5_run box36647_9_gram5_left_eq box36647_9_gram5_right_eq box36647_9_gram6_checked box36647_9_gram17_checked

def box36647_9_gram4 : Tree 11 := .split 1 0x4251 4 6 (-148219712155364) box36647_9_gram5 box36647_9_gram72
private theorem box36647_9_gram4_checked : box36647_9_gram4.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram4_run box36647_9_gram4_left_eq box36647_9_gram4_right_eq box36647_9_gram5_checked box36647_9_gram72_checked

def box36647_9_gram104 : Tree 11 := .split 0 0x0 4 5 (72774703502950) box36647_9_gram105 box36647_9_gram140
private theorem box36647_9_gram104_checked : box36647_9_gram104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram92_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram104_run box36647_9_gram104_left_eq box36647_9_gram104_right_eq box36647_9_gram105_checked box36647_9_gram140_checked

def box36647_9_gram92 : Tree 11 := .split 2 0xa4968694 5 6 (47626367285479) box36647_9_gram93 box36647_9_gram104
private theorem box36647_9_gram92_checked : box36647_9_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram91_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram92_run box36647_9_gram92_left_eq box36647_9_gram92_right_eq box36647_9_gram93_checked box36647_9_gram104_checked

def box36647_9_gram91 : Tree 11 := .split 0 0x0 4 6 (-148219712155364) box36647_9_gram92 box36647_9_gram173
private theorem box36647_9_gram91_checked : box36647_9_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram91_run box36647_9_gram91_left_eq box36647_9_gram91_right_eq box36647_9_gram92_checked box36647_9_gram173_checked

def box36647_9_gram3 : Tree 11 := .split 2 0x61a5a265 4 5 (47626367285479) box36647_9_gram4 box36647_9_gram91
private theorem box36647_9_gram3_checked : box36647_9_gram3.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram3_run box36647_9_gram3_left_eq box36647_9_gram3_right_eq box36647_9_gram4_checked box36647_9_gram91_checked

def box36647_9_gram217 : Tree 11 := .split 2 0xa2655062 4 5 (22478031068008) box36647_9_gram218 box36647_9_gram239
private theorem box36647_9_gram217_checked : box36647_9_gram217.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram181_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram217_run box36647_9_gram217_left_eq box36647_9_gram217_right_eq box36647_9_gram218_checked box36647_9_gram239_checked

def box36647_9_gram181 : Tree 11 := .split 2 0xa4968694 5 6 (123071375937892) box36647_9_gram182 box36647_9_gram217
private theorem box36647_9_gram181_checked : box36647_9_gram181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram180_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram181_run box36647_9_gram181_left_eq box36647_9_gram181_right_eq box36647_9_gram182_checked box36647_9_gram217_checked

def box36647_9_gram180 : Tree 11 := .split 1 0x4251 4 6 (-148219712155364) box36647_9_gram181 box36647_9_gram258
private theorem box36647_9_gram180_checked : box36647_9_gram180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram179_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram180_run box36647_9_gram180_left_eq box36647_9_gram180_right_eq box36647_9_gram181_checked box36647_9_gram258_checked

def box36647_9_gram275 : Tree 11 := .split 0 0x0 5 6 (123071375937892) box36647_9_gram276 box36647_9_gram297
private theorem box36647_9_gram275_checked : box36647_9_gram275.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram274_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram275_run box36647_9_gram275_left_eq box36647_9_gram275_right_eq box36647_9_gram276_checked box36647_9_gram297_checked

def box36647_9_gram274 : Tree 11 := .split 1 0xa496 4 5 (72774703502950) box36647_9_gram275 box36647_9_gram314
private theorem box36647_9_gram274_checked : box36647_9_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram273_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram274_run box36647_9_gram274_left_eq box36647_9_gram274_right_eq box36647_9_gram275_checked box36647_9_gram314_checked

def box36647_9_gram273 : Tree 11 := .split 0 0x0 4 6 (-148219712155364) box36647_9_gram274 box36647_9_gram345
private theorem box36647_9_gram273_checked : box36647_9_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram179_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram273_run box36647_9_gram273_left_eq box36647_9_gram273_right_eq box36647_9_gram274_checked box36647_9_gram345_checked

def box36647_9_gram179 : Tree 11 := .split 3 0x615221a5a265 4 5 (47626367285479) box36647_9_gram180 box36647_9_gram273
private theorem box36647_9_gram179_checked : box36647_9_gram179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram178_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram179_run box36647_9_gram179_left_eq box36647_9_gram179_right_eq box36647_9_gram180_checked box36647_9_gram273_checked

def box36647_9_gram357 : Tree 11 := .split 2 0x21a5a265 4 5 (22478031068008) box36647_9_gram358 box36647_9_gram393
private theorem box36647_9_gram357_checked : box36647_9_gram357.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram356_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram357_run box36647_9_gram357_left_eq box36647_9_gram357_right_eq box36647_9_gram358_checked box36647_9_gram393_checked

def box36647_9_gram418 : Tree 11 := .split 5 0x76a5a752a05221a5a265 4 5 (22478031068008) box36647_9_gram419 box36647_9_gram448
private theorem box36647_9_gram418_checked : box36647_9_gram418.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram356_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram418_run box36647_9_gram418_left_eq box36647_9_gram418_right_eq box36647_9_gram419_checked box36647_9_gram448_checked

def box36647_9_gram356 : Tree 11 := .split 2 0xa4968694 5 6 (173368048372834) box36647_9_gram357 box36647_9_gram418
private theorem box36647_9_gram356_checked : box36647_9_gram356.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram355_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram356_run box36647_9_gram356_left_eq box36647_9_gram356_right_eq box36647_9_gram357_checked box36647_9_gram418_checked

def box36647_9_gram355 : Tree 11 := .split 0 0x0 4 6 (-148219712155364) box36647_9_gram356 box36647_9_gram455
private theorem box36647_9_gram355_checked : box36647_9_gram355.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram354_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram355_run box36647_9_gram355_left_eq box36647_9_gram355_right_eq box36647_9_gram356_checked box36647_9_gram455_checked

def box36647_9_gram354 : Tree 11 := .split 9 0x215050626052506260529276a26550627652 4 5 (47626367285479) box36647_9_gram355 box36647_9_gram486
private theorem box36647_9_gram354_checked : box36647_9_gram354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram178_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram354_run box36647_9_gram354_left_eq box36647_9_gram354_right_eq box36647_9_gram355_checked box36647_9_gram486_checked

def box36647_9_gram178 : Tree 11 := .split 0 0x0 5 6 (148219712155363) box36647_9_gram179 box36647_9_gram354
private theorem box36647_9_gram178_checked : box36647_9_gram178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram178_run box36647_9_gram178_left_eq box36647_9_gram178_right_eq box36647_9_gram179_checked box36647_9_gram354_checked

def box36647_9_gram2 : Tree 11 := .split 0 0x0 5 6 (97923039720421) box36647_9_gram3 box36647_9_gram178
private theorem box36647_9_gram2_checked : box36647_9_gram2.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram2_run box36647_9_gram2_left_eq box36647_9_gram2_right_eq box36647_9_gram3_checked box36647_9_gram178_checked

def box36647_9_gram1 : Tree 11 := .split 1 0x4251 4 6 (-97923039720422) box36647_9_gram2 box36647_9_gram517
private theorem box36647_9_gram1_checked : box36647_9_gram1.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram1_run box36647_9_gram1_left_eq box36647_9_gram1_right_eq box36647_9_gram2_checked box36647_9_gram517_checked

def box36647_9_gram558 : Tree 11 := .split 0 0x0 4 5 (123071375937892) box36647_9_gram559 box36647_9_gram590
private theorem box36647_9_gram558_checked : box36647_9_gram558.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram550_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram558_run box36647_9_gram558_left_eq box36647_9_gram558_right_eq box36647_9_gram559_checked box36647_9_gram590_checked

def box36647_9_gram550 : Tree 11 := .split 1 0xa496 5 6 (47626367285479) box36647_9_gram551 box36647_9_gram558
private theorem box36647_9_gram550_checked : box36647_9_gram550.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram549_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram550_run box36647_9_gram550_left_eq box36647_9_gram550_right_eq box36647_9_gram551_checked box36647_9_gram558_checked

def box36647_9_gram549 : Tree 11 := .split 0 0x0 4 6 (-148219712155364) box36647_9_gram550 box36647_9_gram613
private theorem box36647_9_gram549_checked : box36647_9_gram549.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram548_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram549_run box36647_9_gram549_left_eq box36647_9_gram549_right_eq box36647_9_gram550_checked box36647_9_gram613_checked

def box36647_9_gram627 : Tree 11 := .split 3 0x9864a49686a4 5 6 (47626367285479) box36647_9_gram628 box36647_9_gram633
private theorem box36647_9_gram627_checked : box36647_9_gram627.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram626_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram627_run box36647_9_gram627_left_eq box36647_9_gram627_right_eq box36647_9_gram628_checked box36647_9_gram633_checked

def box36647_9_gram626 : Tree 11 := .split 7 0x2150405195415041a45140515041 4 6 (-148219712155364) box36647_9_gram627 box36647_9_gram654
private theorem box36647_9_gram626_checked : box36647_9_gram626.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram548_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram626_run box36647_9_gram626_left_eq box36647_9_gram626_right_eq box36647_9_gram627_checked box36647_9_gram654_checked

def box36647_9_gram548 : Tree 11 := .split 1 0x61a5 4 5 (148219712155363) box36647_9_gram549 box36647_9_gram626
private theorem box36647_9_gram548_checked : box36647_9_gram548.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram547_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram548_run box36647_9_gram548_left_eq box36647_9_gram548_right_eq box36647_9_gram549_checked box36647_9_gram626_checked

def box36647_9_gram664 : Tree 11 := .split 0 0x0 5 6 (148219712155363) box36647_9_gram665 box36647_9_gram696
private theorem box36647_9_gram664_checked : box36647_9_gram664.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram663_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram664_run box36647_9_gram664_left_eq box36647_9_gram664_right_eq box36647_9_gram665_checked box36647_9_gram696_checked

def box36647_9_gram663 : Tree 11 := .split 2 0x92767652 4 5 (148219712155363) box36647_9_gram664 box36647_9_gram707
private theorem box36647_9_gram663_checked : box36647_9_gram663.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram547_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram663_run box36647_9_gram663_left_eq box36647_9_gram663_right_eq box36647_9_gram664_checked box36647_9_gram707_checked

def box36647_9_gram547 : Tree 11 := .split 0 0x0 5 6 (97923039720421) box36647_9_gram548 box36647_9_gram663
private theorem box36647_9_gram547_checked : box36647_9_gram547.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram546_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram547_run box36647_9_gram547_left_eq box36647_9_gram547_right_eq box36647_9_gram548_checked box36647_9_gram663_checked

def box36647_9_gram546 : Tree 11 := .split 2 0xa4515041 4 6 (-97923039720422) box36647_9_gram547 box36647_9_gram724
private theorem box36647_9_gram546_checked : box36647_9_gram546.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram546_run box36647_9_gram546_left_eq box36647_9_gram546_right_eq box36647_9_gram547_checked box36647_9_gram724_checked

def box36647_9_gram0 : Tree 11 := .split 1 0x3270 4 5 (97923039720421) box36647_9_gram1 box36647_9_gram546
private theorem box36647_9_gram0_checked : box36647_9_gram0.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_start = true :=
  Tree.checkToFrom_split_eq box36647_9_gram0_run box36647_9_gram0_left_eq box36647_9_gram0_right_eq box36647_9_gram1_checked box36647_9_gram546_checked

def box36647_9 : CoherenceTree 11 := .box box36647_9_gram0

theorem box36647_9_checked : box36647_9.withAngles row36647Pattern row36647Orientation.signs row36647Cuts
    (fun _ _ => false) (198086519524310, 198516384590305) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36647Pattern) (s := row36647Orientation.signs) (cuts := row36647Cuts)
    (finish := (fun _ _ => false)) (b := (198086519524310, 198516384590305)) (t := box36647_9_gram0)
    box36647_9_start_eq box36647_9_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
