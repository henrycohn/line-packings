module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram162
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram204
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram212
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram232
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram255
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram270
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram293
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram297
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram338
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram380
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram408
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram415
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram433
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram464
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram477
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram497
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram517
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram523
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram538
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram562
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram579
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram594
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram620
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram639
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram656
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram668
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram691
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram694
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram708
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram737
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram750
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram767
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram776
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram789
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram799
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram820
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram831
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram842
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram845
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram855
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram862
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram877
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram888
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram893
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.box27686_3_gram894

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27686_3_gram94 : Tree 12 := .split 0 0x0 1 10 (157199288622896) box27686_3_gram95 box27686_3_gram134
private theorem box27686_3_gram94_checked : box27686_3_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram80_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram94_run box27686_3_gram94_left_eq box27686_3_gram94_right_eq box27686_3_gram95_checked box27686_3_gram134_checked

def box27686_3_gram80 : Tree 12 := .split 0 0x0 3 7 (-37811385701198) box27686_3_gram81 box27686_3_gram94
private theorem box27686_3_gram80_checked : box27686_3_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram80_run box27686_3_gram80_left_eq box27686_3_gram80_right_eq box27686_3_gram81_checked box27686_3_gram94_checked

def box27686_3_gram20 : Tree 12 := .split 1 0x9174 1 10 (109871822293413) box27686_3_gram21 box27686_3_gram80
private theorem box27686_3_gram20_checked : box27686_3_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram20_run box27686_3_gram20_left_eq box27686_3_gram20_right_eq box27686_3_gram21_checked box27686_3_gram80_checked

def box27686_3_gram231 : Tree 12 := .split 1 0x4375 1 7 (-86208089128673) box27686_3_gram232 box27686_3_gram255
private theorem box27686_3_gram231_checked : box27686_3_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram211_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram231_run box27686_3_gram231_left_eq box27686_3_gram231_right_eq box27686_3_gram232_checked box27686_3_gram255_checked

def box27686_3_gram211 : Tree 12 := .split 2 0x547175a1 3 7 (-13577571635840) box27686_3_gram212 box27686_3_gram231
private theorem box27686_3_gram211_checked : box27686_3_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram210_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram211_run box27686_3_gram211_left_eq box27686_3_gram211_right_eq box27686_3_gram212_checked box27686_3_gram231_checked

def box27686_3_gram210 : Tree 12 := .split 0 0x0 1 10 (157199288622896) box27686_3_gram211 box27686_3_gram270
private theorem box27686_3_gram210_checked : box27686_3_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram209_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram210_run box27686_3_gram210_left_eq box27686_3_gram210_right_eq box27686_3_gram211_checked box27686_3_gram270_checked

def box27686_3_gram209 : Tree 12 := .split 1 0x7032 1 7 (-62544355963931) box27686_3_gram210 box27686_3_gram293
private theorem box27686_3_gram209_checked : box27686_3_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram203_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram209_run box27686_3_gram209_left_eq box27686_3_gram209_right_eq box27686_3_gram210_checked box27686_3_gram293_checked

def box27686_3_gram203 : Tree 12 := .split 0 0x0 3 7 (-37811385701198) box27686_3_gram204 box27686_3_gram209
private theorem box27686_3_gram203_checked : box27686_3_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram161_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram203_run box27686_3_gram203_left_eq box27686_3_gram203_right_eq box27686_3_gram204_checked box27686_3_gram209_checked

def box27686_3_gram161 : Tree 12 := .split 0 0x0 1 10 (109871822293413) box27686_3_gram162 box27686_3_gram203
private theorem box27686_3_gram161_checked : box27686_3_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram161_run box27686_3_gram161_left_eq box27686_3_gram161_right_eq box27686_3_gram162_checked box27686_3_gram203_checked

def box27686_3_gram19 : Tree 12 := .split 0 0x0 1 7 (-109871822293414) box27686_3_gram20 box27686_3_gram161
private theorem box27686_3_gram19_checked : box27686_3_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram19_run box27686_3_gram19_left_eq box27686_3_gram19_right_eq box27686_3_gram20_checked box27686_3_gram161_checked

def box27686_3_gram1 : Tree 12 := .split 0 0x0 3 7 (-86279013831913) box27686_3_gram2 box27686_3_gram19
private theorem box27686_3_gram1_checked : box27686_3_gram1.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram1_run box27686_3_gram1_left_eq box27686_3_gram1_right_eq box27686_3_gram2_checked box27686_3_gram19_checked

def box27686_3_gram296 : Tree 12 := .split 2 0x91747531 1 10 (109871822293413) box27686_3_gram297 box27686_3_gram338
private theorem box27686_3_gram296_checked : box27686_3_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram295_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram296_run box27686_3_gram296_left_eq box27686_3_gram296_right_eq box27686_3_gram297_checked box27686_3_gram338_checked

def box27686_3_gram407 : Tree 12 := .split 3 0x213070327031 1 10 (62544355963930) box27686_3_gram408 box27686_3_gram415
private theorem box27686_3_gram407_checked : box27686_3_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram379_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram407_run box27686_3_gram407_left_eq box27686_3_gram407_right_eq box27686_3_gram408_checked box27686_3_gram415_checked

def box27686_3_gram379 : Tree 12 := .split 0 0x0 1 7 (-62544355963931) box27686_3_gram380 box27686_3_gram407
private theorem box27686_3_gram379_checked : box27686_3_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram378_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram379_run box27686_3_gram379_left_eq box27686_3_gram379_right_eq box27686_3_gram380_checked box27686_3_gram407_checked

def box27686_3_gram463 : Tree 12 := .split 1 0x87a1 3 7 (83357684625590) box27686_3_gram464 box27686_3_gram477
private theorem box27686_3_gram463_checked : box27686_3_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram462_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram463_run box27686_3_gram463_left_eq box27686_3_gram463_right_eq box27686_3_gram464_checked box27686_3_gram477_checked

def box27686_3_gram522 : Tree 12 := .split 0 0x0 1 10 (86208089128671) box27686_3_gram523 box27686_3_gram538
private theorem box27686_3_gram522_checked : box27686_3_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram516_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram522_run box27686_3_gram522_left_eq box27686_3_gram522_right_eq box27686_3_gram523_checked box27686_3_gram538_checked

def box27686_3_gram516 : Tree 12 := .split 0 0x0 1 7 (-38880622799190) box27686_3_gram517 box27686_3_gram522
private theorem box27686_3_gram516_checked : box27686_3_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram496_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram516_run box27686_3_gram516_left_eq box27686_3_gram516_right_eq box27686_3_gram517_checked box27686_3_gram522_checked

def box27686_3_gram496 : Tree 12 := .split 0 0x0 3 7 (83357684625590) box27686_3_gram497 box27686_3_gram516
private theorem box27686_3_gram496_checked : box27686_3_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram462_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram496_run box27686_3_gram496_left_eq box27686_3_gram496_right_eq box27686_3_gram497_checked box27686_3_gram516_checked

def box27686_3_gram462 : Tree 12 := .split 0 0x0 1 10 (62544355963930) box27686_3_gram463 box27686_3_gram496
private theorem box27686_3_gram462_checked : box27686_3_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram432_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram462_run box27686_3_gram462_left_eq box27686_3_gram462_right_eq box27686_3_gram463_checked box27686_3_gram496_checked

def box27686_3_gram432 : Tree 12 := .split 0 0x0 1 7 (-62544355963931) box27686_3_gram433 box27686_3_gram462
private theorem box27686_3_gram432_checked : box27686_3_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram378_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram432_run box27686_3_gram432_left_eq box27686_3_gram432_right_eq box27686_3_gram433_checked box27686_3_gram462_checked

def box27686_3_gram378 : Tree 12 := .split 0 0x0 3 7 (59123870560233) box27686_3_gram379 box27686_3_gram432
private theorem box27686_3_gram378_checked : box27686_3_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram377_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram378_run box27686_3_gram378_left_eq box27686_3_gram378_right_eq box27686_3_gram379_checked box27686_3_gram432_checked

def box27686_3_gram561 : Tree 12 := .split 1 0x4375 1 7 (-86208089128673) box27686_3_gram562 box27686_3_gram579
private theorem box27686_3_gram561_checked : box27686_3_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram560_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram561_run box27686_3_gram561_left_eq box27686_3_gram561_right_eq box27686_3_gram562_checked box27686_3_gram579_checked

def box27686_3_gram560 : Tree 12 := .split 2 0x547175a1 3 7 (34890056494875) box27686_3_gram561 box27686_3_gram594
private theorem box27686_3_gram560_checked : box27686_3_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram559_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram560_run box27686_3_gram560_left_eq box27686_3_gram560_right_eq box27686_3_gram561_checked box27686_3_gram594_checked

def box27686_3_gram619 : Tree 12 := .split 3 0x43a7a471a351 3 7 (34890056494875) box27686_3_gram620 box27686_3_gram639
private theorem box27686_3_gram619_checked : box27686_3_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram559_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram619_run box27686_3_gram619_left_eq box27686_3_gram619_right_eq box27686_3_gram620_checked box27686_3_gram639_checked

def box27686_3_gram559 : Tree 12 := .split 0 0x0 1 10 (157199288622896) box27686_3_gram560 box27686_3_gram619
private theorem box27686_3_gram559_checked : box27686_3_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram558_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram559_run box27686_3_gram559_left_eq box27686_3_gram559_right_eq box27686_3_gram560_checked box27686_3_gram619_checked

def box27686_3_gram667 : Tree 12 := .split 5 0x21732130321021733270 1 7 (-38880622799190) box27686_3_gram668 box27686_3_gram691
private theorem box27686_3_gram667_checked : box27686_3_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram655_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram667_run box27686_3_gram667_left_eq box27686_3_gram667_right_eq box27686_3_gram668_checked box27686_3_gram691_checked

def box27686_3_gram655 : Tree 12 := .split 0 0x0 3 7 (34890056494875) box27686_3_gram656 box27686_3_gram667
private theorem box27686_3_gram655_checked : box27686_3_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram654_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram655_run box27686_3_gram655_left_eq box27686_3_gram655_right_eq box27686_3_gram656_checked box27686_3_gram667_checked

def box27686_3_gram654 : Tree 12 := .split 1 0x7031 1 10 (157199288622896) box27686_3_gram655 box27686_3_gram694
private theorem box27686_3_gram654_checked : box27686_3_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram558_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram654_run box27686_3_gram654_left_eq box27686_3_gram654_right_eq box27686_3_gram655_checked box27686_3_gram694_checked

def box27686_3_gram558 : Tree 12 := .split 0 0x0 1 7 (-62544355963931) box27686_3_gram559 box27686_3_gram654
private theorem box27686_3_gram558_checked : box27686_3_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram557_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram558_run box27686_3_gram558_left_eq box27686_3_gram558_right_eq box27686_3_gram559_checked box27686_3_gram654_checked

def box27686_3_gram707 : Tree 12 := .split 1 0x75a1 3 7 (83357684625590) box27686_3_gram708 box27686_3_gram737
private theorem box27686_3_gram707_checked : box27686_3_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram706_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram707_run box27686_3_gram707_left_eq box27686_3_gram707_right_eq box27686_3_gram708_checked box27686_3_gram737_checked

def box27686_3_gram706 : Tree 12 := .split 0 0x0 1 10 (157199288622896) box27686_3_gram707 box27686_3_gram750
private theorem box27686_3_gram706_checked : box27686_3_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram705_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram706_run box27686_3_gram706_left_eq box27686_3_gram706_right_eq box27686_3_gram707_checked box27686_3_gram750_checked

def box27686_3_gram766 : Tree 12 := .split 3 0x954154719173 1 10 (133535555458154) box27686_3_gram767 box27686_3_gram776
private theorem box27686_3_gram766_checked : box27686_3_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram765_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram766_run box27686_3_gram766_left_eq box27686_3_gram766_right_eq box27686_3_gram767_checked box27686_3_gram776_checked

def box27686_3_gram765 : Tree 12 := .split 0 0x0 1 7 (-38880622799190) box27686_3_gram766 box27686_3_gram789
private theorem box27686_3_gram765_checked : box27686_3_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram764_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram765_run box27686_3_gram765_left_eq box27686_3_gram765_right_eq box27686_3_gram766_checked box27686_3_gram789_checked

def box27686_3_gram798 : Tree 12 := .split 0 0x0 1 7 (-38880622799190) box27686_3_gram799 box27686_3_gram820
private theorem box27686_3_gram798_checked : box27686_3_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram764_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram798_run box27686_3_gram798_left_eq box27686_3_gram798_right_eq box27686_3_gram799_checked box27686_3_gram820_checked

def box27686_3_gram764 : Tree 12 := .split 1 0x54a1 3 7 (83357684625590) box27686_3_gram765 box27686_3_gram798
private theorem box27686_3_gram764_checked : box27686_3_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram763_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram764_run box27686_3_gram764_left_eq box27686_3_gram764_right_eq box27686_3_gram765_checked box27686_3_gram798_checked

def box27686_3_gram763 : Tree 12 := .split 0 0x0 1 10 (157199288622896) box27686_3_gram764 box27686_3_gram831
private theorem box27686_3_gram763_checked : box27686_3_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram705_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram763_run box27686_3_gram763_left_eq box27686_3_gram763_right_eq box27686_3_gram764_checked box27686_3_gram831_checked

def box27686_3_gram705 : Tree 12 := .split 0 0x0 1 7 (-62544355963931) box27686_3_gram706 box27686_3_gram763
private theorem box27686_3_gram705_checked : box27686_3_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram557_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram705_run box27686_3_gram705_left_eq box27686_3_gram705_right_eq box27686_3_gram706_checked box27686_3_gram763_checked

def box27686_3_gram557 : Tree 12 := .split 0 0x0 3 7 (59123870560233) box27686_3_gram558 box27686_3_gram705
private theorem box27686_3_gram557_checked : box27686_3_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram377_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram557_run box27686_3_gram557_left_eq box27686_3_gram557_right_eq box27686_3_gram558_checked box27686_3_gram705_checked

def box27686_3_gram377 : Tree 12 := .split 0 0x0 1 10 (109871822293413) box27686_3_gram378 box27686_3_gram557
private theorem box27686_3_gram377_checked : box27686_3_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram295_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram377_run box27686_3_gram377_left_eq box27686_3_gram377_right_eq box27686_3_gram378_checked box27686_3_gram557_checked

def box27686_3_gram295 : Tree 12 := .split 0 0x0 1 7 (-109871822293414) box27686_3_gram296 box27686_3_gram377
private theorem box27686_3_gram295_checked : box27686_3_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram294_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram295_run box27686_3_gram295_left_eq box27686_3_gram295_right_eq box27686_3_gram296_checked box27686_3_gram377_checked

def box27686_3_gram861 : Tree 12 := .split 0 0x0 1 10 (86208089128671) box27686_3_gram862 box27686_3_gram877
private theorem box27686_3_gram861_checked : box27686_3_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram860_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram861_run box27686_3_gram861_left_eq box27686_3_gram861_right_eq box27686_3_gram862_checked box27686_3_gram877_checked

def box27686_3_gram860 : Tree 12 := .split 1 0x8471 3 7 (131825312756305) box27686_3_gram861 box27686_3_gram888
private theorem box27686_3_gram860_checked : box27686_3_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram854_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram860_run box27686_3_gram860_left_eq box27686_3_gram860_right_eq box27686_3_gram861_checked box27686_3_gram888_checked

def box27686_3_gram854 : Tree 12 := .split 0 0x0 1 7 (-52630962131284) box27686_3_gram855 box27686_3_gram860
private theorem box27686_3_gram854_checked : box27686_3_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram844_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram854_run box27686_3_gram854_left_eq box27686_3_gram854_right_eq box27686_3_gram855_checked box27686_3_gram860_checked

def box27686_3_gram844 : Tree 12 := .split 0 0x0 1 10 (62544355963930) box27686_3_gram845 box27686_3_gram854
private theorem box27686_3_gram844_checked : box27686_3_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram843_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram844_run box27686_3_gram844_left_eq box27686_3_gram844_right_eq box27686_3_gram845_checked box27686_3_gram854_checked

def box27686_3_gram843 : Tree 12 := .split 0 0x0 3 7 (156059126821663) box27686_3_gram844 box27686_3_gram893
private theorem box27686_3_gram843_checked : box27686_3_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram841_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram843_run box27686_3_gram843_left_eq box27686_3_gram843_right_eq box27686_3_gram844_checked box27686_3_gram893_checked

def box27686_3_gram841 : Tree 12 := .split 0 0x0 1 7 (-90045034628119) box27686_3_gram842 box27686_3_gram843
private theorem box27686_3_gram841_checked : box27686_3_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram840_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram841_run box27686_3_gram841_left_eq box27686_3_gram841_right_eq box27686_3_gram842_checked box27686_3_gram843_checked

def box27686_3_gram840 : Tree 12 := .split 0 0x0 1 10 (109871822293413) box27686_3_gram841 box27686_3_gram894
private theorem box27686_3_gram840_checked : box27686_3_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram294_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram840_run box27686_3_gram840_left_eq box27686_3_gram840_right_eq box27686_3_gram841_checked box27686_3_gram894_checked

def box27686_3_gram294 : Tree 12 := .split 0 0x0 3 7 (107591498690948) box27686_3_gram295 box27686_3_gram840
private theorem box27686_3_gram294_checked : box27686_3_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram294_run box27686_3_gram294_left_eq box27686_3_gram294_right_eq box27686_3_gram295_checked box27686_3_gram840_checked

def box27686_3_gram0 : Tree 12 := .split 8 0x32102130321064724390914021303210 3 7 (10656242429518) box27686_3_gram1 box27686_3_gram294
private theorem box27686_3_gram0_checked : box27686_3_gram0.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_start = true :=
  Tree.checkToFrom_split_eq box27686_3_gram0_run box27686_3_gram0_left_eq box27686_3_gram0_right_eq box27686_3_gram1_checked box27686_3_gram294_checked

def box27686_3 : CoherenceTree 12 := .box box27686_3_gram0

theorem box27686_3_checked : box27686_3.withAngles row27686Pattern row27686Orientation.signs row27686Cuts
    (fun _ _ => false) (204342036998912, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27686Pattern) (s := row27686Orientation.signs) (cuts := row27686Cuts)
    (finish := (fun _ _ => false)) (b := (204342036998912, 204526754952379)) (t := box27686_3_gram0)
    box27686_3_start_eq box27686_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
