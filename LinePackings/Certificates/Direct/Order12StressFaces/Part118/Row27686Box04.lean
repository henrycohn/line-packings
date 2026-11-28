module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram162
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram206
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram214
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram232
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram251
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram266
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram289
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram295
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram338
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram380
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram410
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram419
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram437
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram470
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram487
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram507
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram527
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram533
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram548
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram572
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram589
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram604
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram632
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram651
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram668
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram681
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram704
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram718
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram747
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram760
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram776
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram797
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram811
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram830
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram841
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram852
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram855
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram865
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram872
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram887
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram898
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram903
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.box27686_4_gram904

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27686_4_gram94 : Tree 12 := .split 0 0x0 1 10 (157471987160355) box27686_4_gram95 box27686_4_gram134
private theorem box27686_4_gram94_checked : box27686_4_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram80_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram94_run box27686_4_gram94_left_eq box27686_4_gram94_right_eq box27686_4_gram95_checked box27686_4_gram134_checked

def box27686_4_gram80 : Tree 12 := .split 0 0x0 3 7 (-37358548929089) box27686_4_gram81 box27686_4_gram94
private theorem box27686_4_gram80_checked : box27686_4_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram80_run box27686_4_gram80_left_eq box27686_4_gram80_right_eq box27686_4_gram81_checked box27686_4_gram94_checked

def box27686_4_gram20 : Tree 12 := .split 1 0x9174 1 10 (110232501414865) box27686_4_gram21 box27686_4_gram80
private theorem box27686_4_gram20_checked : box27686_4_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram20_run box27686_4_gram20_left_eq box27686_4_gram20_right_eq box27686_4_gram21_checked box27686_4_gram80_checked

def box27686_4_gram231 : Tree 12 := .split 0 0x0 1 7 (-86612758542121) box27686_4_gram232 box27686_4_gram251
private theorem box27686_4_gram231_checked : box27686_4_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram213_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram231_run box27686_4_gram231_left_eq box27686_4_gram231_right_eq box27686_4_gram232_checked box27686_4_gram251_checked

def box27686_4_gram213 : Tree 12 := .split 3 0x4375547175a1 3 7 (-13151546745596) box27686_4_gram214 box27686_4_gram231
private theorem box27686_4_gram213_checked : box27686_4_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram212_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram213_run box27686_4_gram213_left_eq box27686_4_gram213_right_eq box27686_4_gram214_checked box27686_4_gram231_checked

def box27686_4_gram212 : Tree 12 := .split 0 0x0 1 10 (157471987160355) box27686_4_gram213 box27686_4_gram266
private theorem box27686_4_gram212_checked : box27686_4_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram211_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram212_run box27686_4_gram212_left_eq box27686_4_gram212_right_eq box27686_4_gram213_checked box27686_4_gram266_checked

def box27686_4_gram211 : Tree 12 := .split 1 0x7032 1 7 (-62993015669376) box27686_4_gram212 box27686_4_gram289
private theorem box27686_4_gram211_checked : box27686_4_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram205_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram211_run box27686_4_gram211_left_eq box27686_4_gram211_right_eq box27686_4_gram212_checked box27686_4_gram289_checked

def box27686_4_gram205 : Tree 12 := .split 0 0x0 3 7 (-37358548929089) box27686_4_gram206 box27686_4_gram211
private theorem box27686_4_gram205_checked : box27686_4_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram161_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram205_run box27686_4_gram205_left_eq box27686_4_gram205_right_eq box27686_4_gram206_checked box27686_4_gram211_checked

def box27686_4_gram161 : Tree 12 := .split 0 0x0 1 10 (110232501414865) box27686_4_gram162 box27686_4_gram205
private theorem box27686_4_gram161_checked : box27686_4_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram161_run box27686_4_gram161_left_eq box27686_4_gram161_right_eq box27686_4_gram162_checked box27686_4_gram205_checked

def box27686_4_gram19 : Tree 12 := .split 0 0x0 1 7 (-110232501414866) box27686_4_gram20 box27686_4_gram161
private theorem box27686_4_gram19_checked : box27686_4_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram19_run box27686_4_gram19_left_eq box27686_4_gram19_right_eq box27686_4_gram20_checked box27686_4_gram161_checked

def box27686_4_gram1 : Tree 12 := .split 0 0x0 3 7 (-85772553296075) box27686_4_gram2 box27686_4_gram19
private theorem box27686_4_gram1_checked : box27686_4_gram1.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram1_run box27686_4_gram1_left_eq box27686_4_gram1_right_eq box27686_4_gram2_checked box27686_4_gram19_checked

def box27686_4_gram294 : Tree 12 := .split 1 0x9174 1 10 (110232501414865) box27686_4_gram295 box27686_4_gram338
private theorem box27686_4_gram294_checked : box27686_4_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram293_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram294_run box27686_4_gram294_left_eq box27686_4_gram294_right_eq box27686_4_gram295_checked box27686_4_gram338_checked

def box27686_4_gram409 : Tree 12 := .split 8 0x21307032327070323270703232707031 1 10 (62993015669375) box27686_4_gram410 box27686_4_gram419
private theorem box27686_4_gram409_checked : box27686_4_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram379_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram409_run box27686_4_gram409_left_eq box27686_4_gram409_right_eq box27686_4_gram410_checked box27686_4_gram419_checked

def box27686_4_gram379 : Tree 12 := .split 0 0x0 1 7 (-62993015669376) box27686_4_gram380 box27686_4_gram409
private theorem box27686_4_gram379_checked : box27686_4_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram378_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram379_run box27686_4_gram379_left_eq box27686_4_gram379_right_eq box27686_4_gram380_checked box27686_4_gram409_checked

def box27686_4_gram469 : Tree 12 := .split 1 0x87a1 3 7 (83676461988377) box27686_4_gram470 box27686_4_gram487
private theorem box27686_4_gram469_checked : box27686_4_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram468_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram469_run box27686_4_gram469_left_eq box27686_4_gram469_right_eq box27686_4_gram470_checked box27686_4_gram487_checked

def box27686_4_gram532 : Tree 12 := .split 0 0x0 1 10 (86612758542120) box27686_4_gram533 box27686_4_gram548
private theorem box27686_4_gram532_checked : box27686_4_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram526_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram532_run box27686_4_gram532_left_eq box27686_4_gram532_right_eq box27686_4_gram533_checked box27686_4_gram548_checked

def box27686_4_gram526 : Tree 12 := .split 0 0x0 1 7 (-39373272796631) box27686_4_gram527 box27686_4_gram532
private theorem box27686_4_gram526_checked : box27686_4_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram506_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram526_run box27686_4_gram526_left_eq box27686_4_gram526_right_eq box27686_4_gram527_checked box27686_4_gram532_checked

def box27686_4_gram506 : Tree 12 := .split 0 0x0 3 7 (83676461988377) box27686_4_gram507 box27686_4_gram526
private theorem box27686_4_gram506_checked : box27686_4_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram468_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram506_run box27686_4_gram506_left_eq box27686_4_gram506_right_eq box27686_4_gram507_checked box27686_4_gram526_checked

def box27686_4_gram468 : Tree 12 := .split 0 0x0 1 10 (62993015669375) box27686_4_gram469 box27686_4_gram506
private theorem box27686_4_gram468_checked : box27686_4_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram436_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram468_run box27686_4_gram468_left_eq box27686_4_gram468_right_eq box27686_4_gram469_checked box27686_4_gram506_checked

def box27686_4_gram436 : Tree 12 := .split 0 0x0 1 7 (-62993015669376) box27686_4_gram437 box27686_4_gram468
private theorem box27686_4_gram436_checked : box27686_4_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram378_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram436_run box27686_4_gram436_left_eq box27686_4_gram436_right_eq box27686_4_gram437_checked box27686_4_gram468_checked

def box27686_4_gram378 : Tree 12 := .split 0 0x0 3 7 (59469459804884) box27686_4_gram379 box27686_4_gram436
private theorem box27686_4_gram378_checked : box27686_4_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram377_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram378_run box27686_4_gram378_left_eq box27686_4_gram378_right_eq box27686_4_gram379_checked box27686_4_gram436_checked

def box27686_4_gram571 : Tree 12 := .split 1 0x4375 1 7 (-86612758542121) box27686_4_gram572 box27686_4_gram589
private theorem box27686_4_gram571_checked : box27686_4_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram570_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram571_run box27686_4_gram571_left_eq box27686_4_gram571_right_eq box27686_4_gram572_checked box27686_4_gram589_checked

def box27686_4_gram570 : Tree 12 := .split 2 0x547175a1 3 7 (35262457621391) box27686_4_gram571 box27686_4_gram604
private theorem box27686_4_gram570_checked : box27686_4_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram569_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram570_run box27686_4_gram570_left_eq box27686_4_gram570_right_eq box27686_4_gram571_checked box27686_4_gram604_checked

def box27686_4_gram631 : Tree 12 := .split 3 0x43a7a471a351 3 7 (35262457621391) box27686_4_gram632 box27686_4_gram651
private theorem box27686_4_gram631_checked : box27686_4_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram569_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram631_run box27686_4_gram631_left_eq box27686_4_gram631_right_eq box27686_4_gram632_checked box27686_4_gram651_checked

def box27686_4_gram569 : Tree 12 := .split 0 0x0 1 10 (157471987160355) box27686_4_gram570 box27686_4_gram631
private theorem box27686_4_gram569_checked : box27686_4_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram568_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram569_run box27686_4_gram569_left_eq box27686_4_gram569_right_eq box27686_4_gram570_checked box27686_4_gram631_checked

def box27686_4_gram667 : Tree 12 := .split 0 0x0 3 7 (35262457621391) box27686_4_gram668 box27686_4_gram681
private theorem box27686_4_gram667_checked : box27686_4_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram666_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram667_run box27686_4_gram667_left_eq box27686_4_gram667_right_eq box27686_4_gram668_checked box27686_4_gram681_checked

def box27686_4_gram666 : Tree 12 := .split 1 0x7031 1 10 (157471987160355) box27686_4_gram667 box27686_4_gram704
private theorem box27686_4_gram666_checked : box27686_4_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram568_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram666_run box27686_4_gram666_left_eq box27686_4_gram666_right_eq box27686_4_gram667_checked box27686_4_gram704_checked

def box27686_4_gram568 : Tree 12 := .split 0 0x0 1 7 (-62993015669376) box27686_4_gram569 box27686_4_gram666
private theorem box27686_4_gram568_checked : box27686_4_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram567_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram568_run box27686_4_gram568_left_eq box27686_4_gram568_right_eq box27686_4_gram569_checked box27686_4_gram666_checked

def box27686_4_gram717 : Tree 12 := .split 1 0x75a1 3 7 (83676461988377) box27686_4_gram718 box27686_4_gram747
private theorem box27686_4_gram717_checked : box27686_4_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram716_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram717_run box27686_4_gram717_left_eq box27686_4_gram717_right_eq box27686_4_gram718_checked box27686_4_gram747_checked

def box27686_4_gram716 : Tree 12 := .split 0 0x0 1 10 (157471987160355) box27686_4_gram717 box27686_4_gram760
private theorem box27686_4_gram716_checked : box27686_4_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram715_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram716_run box27686_4_gram716_left_eq box27686_4_gram716_right_eq box27686_4_gram717_checked box27686_4_gram760_checked

def box27686_4_gram775 : Tree 12 := .split 0 0x0 1 7 (-39373272796631) box27686_4_gram776 box27686_4_gram797
private theorem box27686_4_gram775_checked : box27686_4_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram774_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram775_run box27686_4_gram775_left_eq box27686_4_gram775_right_eq box27686_4_gram776_checked box27686_4_gram797_checked

def box27686_4_gram810 : Tree 12 := .split 0 0x0 1 7 (-39373272796631) box27686_4_gram811 box27686_4_gram830
private theorem box27686_4_gram810_checked : box27686_4_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram774_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram810_run box27686_4_gram810_left_eq box27686_4_gram810_right_eq box27686_4_gram811_checked box27686_4_gram830_checked

def box27686_4_gram774 : Tree 12 := .split 0 0x0 3 7 (83676461988377) box27686_4_gram775 box27686_4_gram810
private theorem box27686_4_gram774_checked : box27686_4_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram773_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram774_run box27686_4_gram774_left_eq box27686_4_gram774_right_eq box27686_4_gram775_checked box27686_4_gram810_checked

def box27686_4_gram773 : Tree 12 := .split 0 0x0 1 10 (157471987160355) box27686_4_gram774 box27686_4_gram841
private theorem box27686_4_gram773_checked : box27686_4_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram715_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram773_run box27686_4_gram773_left_eq box27686_4_gram773_right_eq box27686_4_gram774_checked box27686_4_gram841_checked

def box27686_4_gram715 : Tree 12 := .split 0 0x0 1 7 (-62993015669376) box27686_4_gram716 box27686_4_gram773
private theorem box27686_4_gram715_checked : box27686_4_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram567_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram715_run box27686_4_gram715_left_eq box27686_4_gram715_right_eq box27686_4_gram716_checked box27686_4_gram773_checked

def box27686_4_gram567 : Tree 12 := .split 0 0x0 3 7 (59469459804884) box27686_4_gram568 box27686_4_gram715
private theorem box27686_4_gram567_checked : box27686_4_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram377_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram567_run box27686_4_gram567_left_eq box27686_4_gram567_right_eq box27686_4_gram568_checked box27686_4_gram715_checked

def box27686_4_gram377 : Tree 12 := .split 0 0x0 1 10 (110232501414865) box27686_4_gram378 box27686_4_gram567
private theorem box27686_4_gram377_checked : box27686_4_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram293_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram377_run box27686_4_gram377_left_eq box27686_4_gram377_right_eq box27686_4_gram378_checked box27686_4_gram567_checked

def box27686_4_gram293 : Tree 12 := .split 0 0x0 1 7 (-110232501414866) box27686_4_gram294 box27686_4_gram377
private theorem box27686_4_gram293_checked : box27686_4_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram292_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram293_run box27686_4_gram293_left_eq box27686_4_gram293_right_eq box27686_4_gram294_checked box27686_4_gram377_checked

def box27686_4_gram871 : Tree 12 := .split 0 0x0 1 10 (86612758542120) box27686_4_gram872 box27686_4_gram887
private theorem box27686_4_gram871_checked : box27686_4_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram870_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram871_run box27686_4_gram871_left_eq box27686_4_gram871_right_eq box27686_4_gram872_checked box27686_4_gram887_checked

def box27686_4_gram870 : Tree 12 := .split 1 0x8471 3 7 (132090466355364) box27686_4_gram871 box27686_4_gram898
private theorem box27686_4_gram870_checked : box27686_4_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram864_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram870_run box27686_4_gram870_left_eq box27686_4_gram870_right_eq box27686_4_gram871_checked box27686_4_gram898_checked

def box27686_4_gram864 : Tree 12 := .split 0 0x0 1 7 (-52720326392762) box27686_4_gram865 box27686_4_gram870
private theorem box27686_4_gram864_checked : box27686_4_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram854_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram864_run box27686_4_gram864_left_eq box27686_4_gram864_right_eq box27686_4_gram865_checked box27686_4_gram870_checked

def box27686_4_gram854 : Tree 12 := .split 0 0x0 1 10 (62993015669375) box27686_4_gram855 box27686_4_gram864
private theorem box27686_4_gram854_checked : box27686_4_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram853_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram854_run box27686_4_gram854_left_eq box27686_4_gram854_right_eq box27686_4_gram855_checked box27686_4_gram864_checked

def box27686_4_gram853 : Tree 12 := .split 0 0x0 3 7 (156297468538858) box27686_4_gram854 box27686_4_gram903
private theorem box27686_4_gram853_checked : box27686_4_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram851_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram853_run box27686_4_gram853_left_eq box27686_4_gram853_right_eq box27686_4_gram854_checked box27686_4_gram903_checked

def box27686_4_gram851 : Tree 12 := .split 0 0x0 1 7 (-89687122861637) box27686_4_gram852 box27686_4_gram853
private theorem box27686_4_gram851_checked : box27686_4_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram850_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram851_run box27686_4_gram851_left_eq box27686_4_gram851_right_eq box27686_4_gram852_checked box27686_4_gram853_checked

def box27686_4_gram850 : Tree 12 := .split 0 0x0 1 10 (110232501414865) box27686_4_gram851 box27686_4_gram904
private theorem box27686_4_gram850_checked : box27686_4_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram292_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram850_run box27686_4_gram850_left_eq box27686_4_gram850_right_eq box27686_4_gram851_checked box27686_4_gram904_checked

def box27686_4_gram292 : Tree 12 := .split 0 0x0 3 7 (107883464171871) box27686_4_gram293 box27686_4_gram850
private theorem box27686_4_gram292_checked : box27686_4_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram292_run box27686_4_gram292_left_eq box27686_4_gram292_right_eq box27686_4_gram293_checked box27686_4_gram850_checked

def box27686_4_gram0 : Tree 12 := .split 7 0x3210213032106472439091402130 3 7 (11055455437898) box27686_4_gram1 box27686_4_gram292
private theorem box27686_4_gram0_checked : box27686_4_gram0.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_start = true :=
  Tree.checkToFrom_split_eq box27686_4_gram0_run box27686_4_gram0_left_eq box27686_4_gram0_right_eq box27686_4_gram1_checked box27686_4_gram292_checked

def box27686_4 : CoherenceTree 12 := .box box27686_4_gram0

theorem box27686_4_checked : box27686_4.withAngles row27686Pattern row27686Orientation.signs row27686Cuts
    (fun _ _ => false) (204526754952379, 204711472905845) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27686Pattern) (s := row27686Orientation.signs) (cuts := row27686Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204711472905845)) (t := box27686_4_gram0)
    box27686_4_start_eq box27686_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
