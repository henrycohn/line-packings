module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram6
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram20
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram52
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram63
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram84
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram109
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram125
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram158
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram193
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram203
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram222
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram241
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram256
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram275
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram282
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram317
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram341
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram366
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram375
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram423
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram442
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram459
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram466
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram485
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram490
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram497
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram514
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram537
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram575
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram587
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram617
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram636
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram645
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram666
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram672
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram687
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram692
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram704
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram725
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram730
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram747
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.box36647_10_gram764

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36647_10_gram51 : Tree 11 := .split 4 0x615242a621a6a265 4 5 (23591716447107) box36647_10_gram52 box36647_10_gram63
private theorem box36647_10_gram51_checked : box36647_10_gram51.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram51_run box36647_10_gram51_left_eq box36647_10_gram51_right_eq box36647_10_gram52_checked box36647_10_gram63_checked

def box36647_10_gram19 : Tree 11 := .split 1 0x21a6 5 6 (73693011649733) box36647_10_gram20 box36647_10_gram51
private theorem box36647_10_gram19_checked : box36647_10_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram19_run box36647_10_gram19_left_eq box36647_10_gram19_right_eq box36647_10_gram20_checked box36647_10_gram51_checked

def box36647_10_gram5 : Tree 11 := .split 5 0x61949154a49686949564 5 6 (48642364048420) box36647_10_gram6 box36647_10_gram19
private theorem box36647_10_gram5_checked : box36647_10_gram5.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram5_run box36647_10_gram5_left_eq box36647_10_gram5_right_eq box36647_10_gram6_checked box36647_10_gram19_checked

def box36647_10_gram4 : Tree 11 := .split 0 0x0 4 6 (-148844954453674) box36647_10_gram5 box36647_10_gram84
private theorem box36647_10_gram4_checked : box36647_10_gram4.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram4_run box36647_10_gram4_left_eq box36647_10_gram4_right_eq box36647_10_gram5_checked box36647_10_gram84_checked

def box36647_10_gram124 : Tree 11 := .split 0 0x0 4 5 (73693011649733) box36647_10_gram125 box36647_10_gram158
private theorem box36647_10_gram124_checked : box36647_10_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram108_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram124_run box36647_10_gram124_left_eq box36647_10_gram124_right_eq box36647_10_gram125_checked box36647_10_gram158_checked

def box36647_10_gram108 : Tree 11 := .split 1 0xa496 5 6 (48642364048420) box36647_10_gram109 box36647_10_gram124
private theorem box36647_10_gram108_checked : box36647_10_gram108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram107_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram108_run box36647_10_gram108_left_eq box36647_10_gram108_right_eq box36647_10_gram109_checked box36647_10_gram124_checked

def box36647_10_gram107 : Tree 11 := .split 0 0x0 4 6 (-148844954453674) box36647_10_gram108 box36647_10_gram193
private theorem box36647_10_gram107_checked : box36647_10_gram107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram107_run box36647_10_gram107_left_eq box36647_10_gram107_right_eq box36647_10_gram108_checked box36647_10_gram193_checked

def box36647_10_gram3 : Tree 11 := .split 2 0x61a5a265 4 5 (48642364048420) box36647_10_gram4 box36647_10_gram107
private theorem box36647_10_gram3_checked : box36647_10_gram3.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram3_run box36647_10_gram3_left_eq box36647_10_gram3_right_eq box36647_10_gram4_checked box36647_10_gram107_checked

def box36647_10_gram202 : Tree 11 := .split 2 0x9154a451 4 6 (-173895602054987) box36647_10_gram203 box36647_10_gram222
private theorem box36647_10_gram202_checked : box36647_10_gram202.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram201_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram202_run box36647_10_gram202_left_eq box36647_10_gram202_right_eq box36647_10_gram203_checked box36647_10_gram222_checked

def box36647_10_gram240 : Tree 11 := .split 2 0xa4968694 5 6 (123794306852360) box36647_10_gram241 box36647_10_gram256
private theorem box36647_10_gram240_checked : box36647_10_gram240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram239_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram240_run box36647_10_gram240_left_eq box36647_10_gram240_right_eq box36647_10_gram241_checked box36647_10_gram256_checked

def box36647_10_gram239 : Tree 11 := .split 0 0x0 4 6 (-173895602054987) box36647_10_gram240 box36647_10_gram275
private theorem box36647_10_gram239_checked : box36647_10_gram239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram201_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram239_run box36647_10_gram239_left_eq box36647_10_gram239_right_eq box36647_10_gram240_checked box36647_10_gram275_checked

def box36647_10_gram201 : Tree 11 := .split 1 0xa265 4 5 (23591716447107) box36647_10_gram202 box36647_10_gram239
private theorem box36647_10_gram201_checked : box36647_10_gram201.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram200_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram201_run box36647_10_gram201_left_eq box36647_10_gram201_right_eq box36647_10_gram202_checked box36647_10_gram239_checked

def box36647_10_gram281 : Tree 11 := .split 3 0xa06221a5a265 4 5 (23591716447107) box36647_10_gram282 box36647_10_gram317
private theorem box36647_10_gram281_checked : box36647_10_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram280_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram281_run box36647_10_gram281_left_eq box36647_10_gram281_right_eq box36647_10_gram282_checked box36647_10_gram317_checked

def box36647_10_gram340 : Tree 11 := .split 4 0x76a5a75221a5a265 4 5 (23591716447107) box36647_10_gram341 box36647_10_gram366
private theorem box36647_10_gram340_checked : box36647_10_gram340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram280_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram340_run box36647_10_gram340_left_eq box36647_10_gram340_right_eq box36647_10_gram341_checked box36647_10_gram366_checked

def box36647_10_gram280 : Tree 11 := .split 4 0x9276506276526052 5 6 (173895602054986) box36647_10_gram281 box36647_10_gram340
private theorem box36647_10_gram280_checked : box36647_10_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram200_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram280_run box36647_10_gram280_left_eq box36647_10_gram280_right_eq box36647_10_gram281_checked box36647_10_gram340_checked

def box36647_10_gram200 : Tree 11 := .split 2 0xa4968694 5 6 (148844954453673) box36647_10_gram201 box36647_10_gram280
private theorem box36647_10_gram200_checked : box36647_10_gram200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram199_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram200_run box36647_10_gram200_left_eq box36647_10_gram200_right_eq box36647_10_gram201_checked box36647_10_gram280_checked

def box36647_10_gram199 : Tree 11 := .split 1 0x9154 4 6 (-148844954453674) box36647_10_gram200 box36647_10_gram375
private theorem box36647_10_gram199_checked : box36647_10_gram199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram198_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram199_run box36647_10_gram199_left_eq box36647_10_gram199_right_eq box36647_10_gram200_checked box36647_10_gram375_checked

def box36647_10_gram422 : Tree 11 := .split 2 0xa4968694 5 6 (123794306852360) box36647_10_gram423 box36647_10_gram442
private theorem box36647_10_gram422_checked : box36647_10_gram422.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram421_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram422_run box36647_10_gram422_left_eq box36647_10_gram422_right_eq box36647_10_gram423_checked box36647_10_gram442_checked

def box36647_10_gram421 : Tree 11 := .split 0 0x0 4 6 (-173895602054987) box36647_10_gram422 box36647_10_gram459
private theorem box36647_10_gram421_checked : box36647_10_gram421.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram420_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram421_run box36647_10_gram421_left_eq box36647_10_gram421_right_eq box36647_10_gram422_checked box36647_10_gram459_checked

def box36647_10_gram465 : Tree 11 := .split 1 0xa496 5 6 (123794306852360) box36647_10_gram466 box36647_10_gram485
private theorem box36647_10_gram465_checked : box36647_10_gram465.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram464_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram465_run box36647_10_gram465_left_eq box36647_10_gram465_right_eq box36647_10_gram466_checked box36647_10_gram485_checked

def box36647_10_gram464 : Tree 11 := .split 0 0x0 4 6 (-173895602054987) box36647_10_gram465 box36647_10_gram490
private theorem box36647_10_gram464_checked : box36647_10_gram464.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram420_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram464_run box36647_10_gram464_left_eq box36647_10_gram464_right_eq box36647_10_gram465_checked box36647_10_gram490_checked

def box36647_10_gram420 : Tree 11 := .split 0 0x0 4 5 (73693011649733) box36647_10_gram421 box36647_10_gram464
private theorem box36647_10_gram420_checked : box36647_10_gram420.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram419_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram420_run box36647_10_gram420_left_eq box36647_10_gram420_right_eq box36647_10_gram421_checked box36647_10_gram464_checked

def box36647_10_gram419 : Tree 11 := .split 1 0xa496 5 6 (148844954453673) box36647_10_gram420 box36647_10_gram497
private theorem box36647_10_gram419_checked : box36647_10_gram419.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram418_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram419_run box36647_10_gram419_left_eq box36647_10_gram419_right_eq box36647_10_gram420_checked box36647_10_gram497_checked

def box36647_10_gram418 : Tree 11 := .split 0 0x0 4 6 (-148844954453674) box36647_10_gram419 box36647_10_gram514
private theorem box36647_10_gram418_checked : box36647_10_gram418.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram198_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram418_run box36647_10_gram418_left_eq box36647_10_gram418_right_eq box36647_10_gram419_checked box36647_10_gram514_checked

def box36647_10_gram198 : Tree 11 := .split 1 0x5062 4 5 (48642364048420) box36647_10_gram199 box36647_10_gram418
private theorem box36647_10_gram198_checked : box36647_10_gram198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram198_run box36647_10_gram198_left_eq box36647_10_gram198_right_eq box36647_10_gram199_checked box36647_10_gram418_checked

def box36647_10_gram2 : Tree 11 := .split 0 0x0 5 6 (98743659251047) box36647_10_gram3 box36647_10_gram198
private theorem box36647_10_gram2_checked : box36647_10_gram2.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram2_run box36647_10_gram2_left_eq box36647_10_gram2_right_eq box36647_10_gram3_checked box36647_10_gram198_checked

def box36647_10_gram1 : Tree 11 := .split 0 0x0 4 6 (-98743659251047) box36647_10_gram2 box36647_10_gram537
private theorem box36647_10_gram1_checked : box36647_10_gram1.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram1_run box36647_10_gram1_left_eq box36647_10_gram1_right_eq box36647_10_gram2_checked box36647_10_gram537_checked

def box36647_10_gram616 : Tree 11 := .split 1 0xa265 4 5 (123794306852360) box36647_10_gram617 box36647_10_gram636
private theorem box36647_10_gram616_checked : box36647_10_gram616.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram586_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram616_run box36647_10_gram616_left_eq box36647_10_gram616_right_eq box36647_10_gram617_checked box36647_10_gram636_checked

def box36647_10_gram586 : Tree 11 := .split 0 0x0 5 6 (73693011649733) box36647_10_gram587 box36647_10_gram616
private theorem box36647_10_gram586_checked : box36647_10_gram586.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram574_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram586_run box36647_10_gram586_left_eq box36647_10_gram586_right_eq box36647_10_gram587_checked box36647_10_gram616_checked

def box36647_10_gram574 : Tree 11 := .split 1 0xa496 5 6 (48642364048420) box36647_10_gram575 box36647_10_gram586
private theorem box36647_10_gram574_checked : box36647_10_gram574.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram573_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram574_run box36647_10_gram574_left_eq box36647_10_gram574_right_eq box36647_10_gram575_checked box36647_10_gram586_checked

def box36647_10_gram573 : Tree 11 := .split 1 0x9154 4 6 (-148844954453674) box36647_10_gram574 box36647_10_gram645
private theorem box36647_10_gram573_checked : box36647_10_gram573.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram572_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram573_run box36647_10_gram573_left_eq box36647_10_gram573_right_eq box36647_10_gram574_checked box36647_10_gram645_checked

def box36647_10_gram671 : Tree 11 := .split 2 0xa2656152 4 5 (173895602054986) box36647_10_gram672 box36647_10_gram687
private theorem box36647_10_gram671_checked : box36647_10_gram671.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram665_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram671_run box36647_10_gram671_left_eq box36647_10_gram671_right_eq box36647_10_gram672_checked box36647_10_gram687_checked

def box36647_10_gram665 : Tree 11 := .split 3 0x9864a49686a4 5 6 (48642364048420) box36647_10_gram666 box36647_10_gram671
private theorem box36647_10_gram665_checked : box36647_10_gram665.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram664_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram665_run box36647_10_gram665_left_eq box36647_10_gram665_right_eq box36647_10_gram666_checked box36647_10_gram671_checked

def box36647_10_gram664 : Tree 11 := .split 8 0x2150915471545041a451745140519541 4 6 (-148844954453674) box36647_10_gram665 box36647_10_gram692
private theorem box36647_10_gram664_checked : box36647_10_gram664.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram572_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram664_run box36647_10_gram664_left_eq box36647_10_gram664_right_eq box36647_10_gram665_checked box36647_10_gram692_checked

def box36647_10_gram572 : Tree 11 := .split 0 0x0 4 5 (148844954453673) box36647_10_gram573 box36647_10_gram664
private theorem box36647_10_gram572_checked : box36647_10_gram572.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram571_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram572_run box36647_10_gram572_left_eq box36647_10_gram572_right_eq box36647_10_gram573_checked box36647_10_gram664_checked

def box36647_10_gram703 : Tree 11 := .split 1 0xa496 5 6 (148844954453673) box36647_10_gram704 box36647_10_gram725
private theorem box36647_10_gram703_checked : box36647_10_gram703.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram702_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram703_run box36647_10_gram703_left_eq box36647_10_gram703_right_eq box36647_10_gram704_checked box36647_10_gram725_checked

def box36647_10_gram702 : Tree 11 := .split 0 0x0 4 6 (-148844954453674) box36647_10_gram703 box36647_10_gram730
private theorem box36647_10_gram702_checked : box36647_10_gram702.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram701_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram702_run box36647_10_gram702_left_eq box36647_10_gram702_right_eq box36647_10_gram703_checked box36647_10_gram730_checked

def box36647_10_gram701 : Tree 11 := .split 2 0x92767652 4 5 (148844954453673) box36647_10_gram702 box36647_10_gram747
private theorem box36647_10_gram701_checked : box36647_10_gram701.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram571_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram701_run box36647_10_gram701_left_eq box36647_10_gram701_right_eq box36647_10_gram702_checked box36647_10_gram747_checked

def box36647_10_gram571 : Tree 11 := .split 0 0x0 5 6 (98743659251047) box36647_10_gram572 box36647_10_gram701
private theorem box36647_10_gram571_checked : box36647_10_gram571.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram570_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram571_run box36647_10_gram571_left_eq box36647_10_gram571_right_eq box36647_10_gram572_checked box36647_10_gram701_checked

def box36647_10_gram570 : Tree 11 := .split 1 0xa451 4 6 (-98743659251047) box36647_10_gram571 box36647_10_gram764
private theorem box36647_10_gram570_checked : box36647_10_gram570.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram570_run box36647_10_gram570_left_eq box36647_10_gram570_right_eq box36647_10_gram571_checked box36647_10_gram764_checked

def box36647_10_gram0 : Tree 11 := .split 2 0x92763270 4 5 (98743659251047) box36647_10_gram1 box36647_10_gram570
private theorem box36647_10_gram0_checked : box36647_10_gram0.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_start = true :=
  Tree.checkToFrom_split_eq box36647_10_gram0_run box36647_10_gram0_left_eq box36647_10_gram0_right_eq box36647_10_gram1_checked box36647_10_gram570_checked

def box36647_10 : CoherenceTree 11 := .box box36647_10_gram0

theorem box36647_10_checked : box36647_10.withAngles row36647Pattern row36647Orientation.signs row36647Cuts
    (fun _ _ => false) (198516384590305, 198946249656300) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36647Pattern) (s := row36647Orientation.signs) (cuts := row36647Cuts)
    (finish := (fun _ _ => false)) (b := (198516384590305, 198946249656300)) (t := box36647_10_gram0)
    box36647_10_start_eq box36647_10_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
