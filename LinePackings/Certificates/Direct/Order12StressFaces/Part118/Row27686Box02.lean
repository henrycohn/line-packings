module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram178
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram186
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram198
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram213
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram247
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram251
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram292
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram334
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram361
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram383
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram413
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram447
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram465
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram471
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram486
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram508
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram525
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram540
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram566
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram585
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram602
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram611
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram630
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram644
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram671
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram684
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram704
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram723
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram731
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram746
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram757
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram768
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram771
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram781
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram788
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram803
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram814
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram819
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.box27686_2_gram820

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27686_2_gram102 : Tree 12 := .split 0 0x0 1 10 (156926711306594) box27686_2_gram103 box27686_2_gram130
private theorem box27686_2_gram102_checked : box27686_2_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram84_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram102_run box27686_2_gram102_left_eq box27686_2_gram102_right_eq box27686_2_gram103_checked box27686_2_gram130_checked

def box27686_2_gram84 : Tree 12 := .split 0 0x0 1 7 (-156926711306594) box27686_2_gram85 box27686_2_gram102
private theorem box27686_2_gram84_checked : box27686_2_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram70_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram84_run box27686_2_gram84_left_eq box27686_2_gram84_right_eq box27686_2_gram85_checked box27686_2_gram102_checked

def box27686_2_gram70 : Tree 12 := .split 0 0x0 3 7 (-38262903259016) box27686_2_gram71 box27686_2_gram84
private theorem box27686_2_gram70_checked : box27686_2_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram70_run box27686_2_gram70_left_eq box27686_2_gram70_right_eq box27686_2_gram71_checked box27686_2_gram84_checked

def box27686_2_gram16 : Tree 12 := .split 1 0x9174 1 10 (109511385614276) box27686_2_gram17 box27686_2_gram70
private theorem box27686_2_gram16_checked : box27686_2_gram16.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram16_run box27686_2_gram16_left_eq box27686_2_gram16_right_eq box27686_2_gram17_checked box27686_2_gram70_checked

def box27686_2_gram197 : Tree 12 := .split 1 0x4375 1 7 (-85803722768117) box27686_2_gram198 box27686_2_gram213
private theorem box27686_2_gram197_checked : box27686_2_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram185_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram197_run box27686_2_gram197_left_eq box27686_2_gram197_right_eq box27686_2_gram198_checked box27686_2_gram213_checked

def box27686_2_gram185 : Tree 12 := .split 2 0x547175a1 3 7 (-14002409233223) box27686_2_gram186 box27686_2_gram197
private theorem box27686_2_gram185_checked : box27686_2_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram184_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram185_run box27686_2_gram185_left_eq box27686_2_gram185_right_eq box27686_2_gram186_checked box27686_2_gram197_checked

def box27686_2_gram184 : Tree 12 := .split 0 0x0 1 10 (156926711306594) box27686_2_gram185 box27686_2_gram224
private theorem box27686_2_gram184_checked : box27686_2_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram183_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram184_run box27686_2_gram184_left_eq box27686_2_gram184_right_eq box27686_2_gram185_checked box27686_2_gram224_checked

def box27686_2_gram183 : Tree 12 := .split 1 0x7032 1 7 (-62096059921958) box27686_2_gram184 box27686_2_gram247
private theorem box27686_2_gram183_checked : box27686_2_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram177_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram183_run box27686_2_gram183_left_eq box27686_2_gram183_right_eq box27686_2_gram184_checked box27686_2_gram247_checked

def box27686_2_gram177 : Tree 12 := .split 0 0x0 3 7 (-38262903259016) box27686_2_gram178 box27686_2_gram183
private theorem box27686_2_gram177_checked : box27686_2_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram143_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram177_run box27686_2_gram177_left_eq box27686_2_gram177_right_eq box27686_2_gram178_checked box27686_2_gram183_checked

def box27686_2_gram143 : Tree 12 := .split 0 0x0 1 10 (109511385614276) box27686_2_gram144 box27686_2_gram177
private theorem box27686_2_gram143_checked : box27686_2_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram143_run box27686_2_gram143_left_eq box27686_2_gram143_right_eq box27686_2_gram144_checked box27686_2_gram177_checked

def box27686_2_gram15 : Tree 12 := .split 0 0x0 1 7 (-109511385614276) box27686_2_gram16 box27686_2_gram143
private theorem box27686_2_gram15_checked : box27686_2_gram15.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram15_run box27686_2_gram15_left_eq box27686_2_gram15_right_eq box27686_2_gram16_checked box27686_2_gram143_checked

def box27686_2_gram1 : Tree 12 := .split 0 0x0 3 7 (-86783891310601) box27686_2_gram2 box27686_2_gram15
private theorem box27686_2_gram1_checked : box27686_2_gram1.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram1_run box27686_2_gram1_left_eq box27686_2_gram1_right_eq box27686_2_gram2_checked box27686_2_gram15_checked

def box27686_2_gram250 : Tree 12 := .split 2 0x91747531 1 10 (109511385614276) box27686_2_gram251 box27686_2_gram292
private theorem box27686_2_gram250_checked : box27686_2_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram249_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram250_run box27686_2_gram250_left_eq box27686_2_gram250_right_eq box27686_2_gram251_checked box27686_2_gram292_checked

def box27686_2_gram333 : Tree 12 := .split 1 0x7032 1 7 (-62096059921958) box27686_2_gram334 box27686_2_gram361
private theorem box27686_2_gram333_checked : box27686_2_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram332_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram333_run box27686_2_gram333_left_eq box27686_2_gram333_right_eq box27686_2_gram334_checked box27686_2_gram361_checked

def box27686_2_gram470 : Tree 12 := .split 1 0x2130 1 10 (85803722768117) box27686_2_gram471 box27686_2_gram486
private theorem box27686_2_gram470_checked : box27686_2_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram464_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram470_run box27686_2_gram470_left_eq box27686_2_gram470_right_eq box27686_2_gram471_checked box27686_2_gram486_checked

def box27686_2_gram464 : Tree 12 := .split 0 0x0 1 7 (-38388397075799) box27686_2_gram465 box27686_2_gram470
private theorem box27686_2_gram464_checked : box27686_2_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram446_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram464_run box27686_2_gram464_left_eq box27686_2_gram464_right_eq box27686_2_gram465_checked box27686_2_gram470_checked

def box27686_2_gram446 : Tree 12 := .split 0 0x0 3 7 (83039566869948) box27686_2_gram447 box27686_2_gram464
private theorem box27686_2_gram446_checked : box27686_2_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram412_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram446_run box27686_2_gram446_left_eq box27686_2_gram446_right_eq box27686_2_gram447_checked box27686_2_gram464_checked

def box27686_2_gram412 : Tree 12 := .split 0 0x0 1 10 (62096059921958) box27686_2_gram413 box27686_2_gram446
private theorem box27686_2_gram412_checked : box27686_2_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram382_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram412_run box27686_2_gram412_left_eq box27686_2_gram412_right_eq box27686_2_gram413_checked box27686_2_gram446_checked

def box27686_2_gram382 : Tree 12 := .split 0 0x0 1 7 (-62096059921958) box27686_2_gram383 box27686_2_gram412
private theorem box27686_2_gram382_checked : box27686_2_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram332_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram382_run box27686_2_gram382_left_eq box27686_2_gram382_right_eq box27686_2_gram383_checked box27686_2_gram412_checked

def box27686_2_gram332 : Tree 12 := .split 0 0x0 3 7 (58779072844155) box27686_2_gram333 box27686_2_gram382
private theorem box27686_2_gram332_checked : box27686_2_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram331_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram332_run box27686_2_gram332_left_eq box27686_2_gram332_right_eq box27686_2_gram333_checked box27686_2_gram382_checked

def box27686_2_gram507 : Tree 12 := .split 1 0x4375 1 7 (-85803722768117) box27686_2_gram508 box27686_2_gram525
private theorem box27686_2_gram507_checked : box27686_2_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram506_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram507_run box27686_2_gram507_left_eq box27686_2_gram507_right_eq box27686_2_gram508_checked box27686_2_gram525_checked

def box27686_2_gram506 : Tree 12 := .split 2 0x547175a1 3 7 (34518578818362) box27686_2_gram507 box27686_2_gram540
private theorem box27686_2_gram506_checked : box27686_2_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram505_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram506_run box27686_2_gram506_left_eq box27686_2_gram506_right_eq box27686_2_gram507_checked box27686_2_gram540_checked

def box27686_2_gram565 : Tree 12 := .split 5 0x437575a354a1a471a351 3 7 (34518578818362) box27686_2_gram566 box27686_2_gram585
private theorem box27686_2_gram565_checked : box27686_2_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram505_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram565_run box27686_2_gram565_left_eq box27686_2_gram565_right_eq box27686_2_gram566_checked box27686_2_gram585_checked

def box27686_2_gram505 : Tree 12 := .split 0 0x0 1 10 (156926711306594) box27686_2_gram506 box27686_2_gram565
private theorem box27686_2_gram505_checked : box27686_2_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram504_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram505_run box27686_2_gram505_left_eq box27686_2_gram505_right_eq box27686_2_gram506_checked box27686_2_gram565_checked

def box27686_2_gram601 : Tree 12 := .split 0 0x0 3 7 (34518578818362) box27686_2_gram602 box27686_2_gram611
private theorem box27686_2_gram601_checked : box27686_2_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram600_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram601_run box27686_2_gram601_left_eq box27686_2_gram601_right_eq box27686_2_gram602_checked box27686_2_gram611_checked

def box27686_2_gram600 : Tree 12 := .split 4 0x3270703232707031 1 10 (156926711306594) box27686_2_gram601 box27686_2_gram630
private theorem box27686_2_gram600_checked : box27686_2_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram504_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram600_run box27686_2_gram600_left_eq box27686_2_gram600_right_eq box27686_2_gram601_checked box27686_2_gram630_checked

def box27686_2_gram504 : Tree 12 := .split 1 0x7032 1 7 (-62096059921958) box27686_2_gram505 box27686_2_gram600
private theorem box27686_2_gram504_checked : box27686_2_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram503_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram504_run box27686_2_gram504_left_eq box27686_2_gram504_right_eq box27686_2_gram505_checked box27686_2_gram600_checked

def box27686_2_gram643 : Tree 12 := .split 1 0x75a1 3 7 (83039566869948) box27686_2_gram644 box27686_2_gram671
private theorem box27686_2_gram643_checked : box27686_2_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram642_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram643_run box27686_2_gram643_left_eq box27686_2_gram643_right_eq box27686_2_gram644_checked box27686_2_gram671_checked

def box27686_2_gram642 : Tree 12 := .split 0 0x0 1 10 (156926711306594) box27686_2_gram643 box27686_2_gram684
private theorem box27686_2_gram642_checked : box27686_2_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram641_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram642_run box27686_2_gram642_left_eq box27686_2_gram642_right_eq box27686_2_gram643_checked box27686_2_gram684_checked

def box27686_2_gram703 : Tree 12 := .split 0 0x0 1 7 (-38388397075799) box27686_2_gram704 box27686_2_gram723
private theorem box27686_2_gram703_checked : box27686_2_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram702_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram703_run box27686_2_gram703_left_eq box27686_2_gram703_right_eq box27686_2_gram704_checked box27686_2_gram723_checked

def box27686_2_gram730 : Tree 12 := .split 0 0x0 1 7 (-38388397075799) box27686_2_gram731 box27686_2_gram746
private theorem box27686_2_gram730_checked : box27686_2_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram702_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram730_run box27686_2_gram730_left_eq box27686_2_gram730_right_eq box27686_2_gram731_checked box27686_2_gram746_checked

def box27686_2_gram702 : Tree 12 := .split 1 0x54a1 3 7 (83039566869948) box27686_2_gram703 box27686_2_gram730
private theorem box27686_2_gram702_checked : box27686_2_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram701_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram702_run box27686_2_gram702_left_eq box27686_2_gram702_right_eq box27686_2_gram703_checked box27686_2_gram730_checked

def box27686_2_gram701 : Tree 12 := .split 0 0x0 1 10 (156926711306594) box27686_2_gram702 box27686_2_gram757
private theorem box27686_2_gram701_checked : box27686_2_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram641_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram701_run box27686_2_gram701_left_eq box27686_2_gram701_right_eq box27686_2_gram702_checked box27686_2_gram757_checked

def box27686_2_gram641 : Tree 12 := .split 0 0x0 1 7 (-62096059921958) box27686_2_gram642 box27686_2_gram701
private theorem box27686_2_gram641_checked : box27686_2_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram503_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram641_run box27686_2_gram641_left_eq box27686_2_gram641_right_eq box27686_2_gram642_checked box27686_2_gram701_checked

def box27686_2_gram503 : Tree 12 := .split 0 0x0 3 7 (58779072844155) box27686_2_gram504 box27686_2_gram641
private theorem box27686_2_gram503_checked : box27686_2_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram331_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram503_run box27686_2_gram503_left_eq box27686_2_gram503_right_eq box27686_2_gram504_checked box27686_2_gram641_checked

def box27686_2_gram331 : Tree 12 := .split 0 0x0 1 10 (109511385614276) box27686_2_gram332 box27686_2_gram503
private theorem box27686_2_gram331_checked : box27686_2_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram249_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram331_run box27686_2_gram331_left_eq box27686_2_gram331_right_eq box27686_2_gram332_checked box27686_2_gram503_checked

def box27686_2_gram249 : Tree 12 := .split 0 0x0 1 7 (-109511385614276) box27686_2_gram250 box27686_2_gram331
private theorem box27686_2_gram249_checked : box27686_2_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram248_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram249_run box27686_2_gram249_left_eq box27686_2_gram249_right_eq box27686_2_gram250_checked box27686_2_gram331_checked

def box27686_2_gram787 : Tree 12 := .split 0 0x0 1 10 (85803722768117) box27686_2_gram788 box27686_2_gram803
private theorem box27686_2_gram787_checked : box27686_2_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram786_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram787_run box27686_2_gram787_left_eq box27686_2_gram787_right_eq box27686_2_gram788_checked box27686_2_gram803_checked

def box27686_2_gram786 : Tree 12 := .split 1 0x8471 3 7 (131560554921533) box27686_2_gram787 box27686_2_gram814
private theorem box27686_2_gram786_checked : box27686_2_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram780_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram786_run box27686_2_gram786_left_eq box27686_2_gram786_right_eq box27686_2_gram787_checked box27686_2_gram814_checked

def box27686_2_gram780 : Tree 12 := .split 0 0x0 1 7 (-52539737140360) box27686_2_gram781 box27686_2_gram786
private theorem box27686_2_gram780_checked : box27686_2_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram770_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram780_run box27686_2_gram780_left_eq box27686_2_gram780_right_eq box27686_2_gram781_checked box27686_2_gram786_checked

def box27686_2_gram770 : Tree 12 := .split 0 0x0 1 10 (62096059921958) box27686_2_gram771 box27686_2_gram780
private theorem box27686_2_gram770_checked : box27686_2_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram769_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram770_run box27686_2_gram770_left_eq box27686_2_gram770_right_eq box27686_2_gram771_checked box27686_2_gram780_checked

def box27686_2_gram769 : Tree 12 := .split 0 0x0 3 7 (155821048947326) box27686_2_gram770 box27686_2_gram819
private theorem box27686_2_gram769_checked : box27686_2_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram767_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram769_run box27686_2_gram769_left_eq box27686_2_gram769_right_eq box27686_2_gram770_checked box27686_2_gram819_checked

def box27686_2_gram767 : Tree 12 := .split 0 0x0 1 7 (-90398740051079) box27686_2_gram768 box27686_2_gram769
private theorem box27686_2_gram767_checked : box27686_2_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram766_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram767_run box27686_2_gram767_left_eq box27686_2_gram767_right_eq box27686_2_gram768_checked box27686_2_gram769_checked

def box27686_2_gram766 : Tree 12 := .split 0 0x0 1 10 (109511385614276) box27686_2_gram767 box27686_2_gram820
private theorem box27686_2_gram766_checked : box27686_2_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram248_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram766_run box27686_2_gram766_left_eq box27686_2_gram766_right_eq box27686_2_gram767_checked box27686_2_gram820_checked

def box27686_2_gram248 : Tree 12 := .split 0 0x0 3 7 (107300060895741) box27686_2_gram249 box27686_2_gram766
private theorem box27686_2_gram248_checked : box27686_2_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram248_run box27686_2_gram248_left_eq box27686_2_gram248_right_eq box27686_2_gram249_checked box27686_2_gram766_checked

def box27686_2_gram0 : Tree 12 := .split 5 0x32102130647243909140 3 7 (10258084792570) box27686_2_gram1 box27686_2_gram248
private theorem box27686_2_gram0_checked : box27686_2_gram0.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_start = true :=
  Tree.checkToFrom_split_eq box27686_2_gram0_run box27686_2_gram0_left_eq box27686_2_gram0_right_eq box27686_2_gram1_checked box27686_2_gram248_checked

def box27686_2 : CoherenceTree 12 := .box box27686_2_gram0

theorem box27686_2_checked : box27686_2.withAngles row27686Pattern row27686Orientation.signs row27686Cuts
    (fun _ _ => false) (204157319045446, 204342036998912) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27686Pattern) (s := row27686Orientation.signs) (cuts := row27686Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204342036998912)) (t := box27686_2_gram0)
    box27686_2_start_eq box27686_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
