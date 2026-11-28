module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram3
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram15
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram60
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram93
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram127
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram143
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram164
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram203
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram249
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram289
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram304
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram337
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram376
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram395
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram430
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram449
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram470
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram492
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram503
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram532
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram543
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram553
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram583
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram605
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram622
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram653
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram693
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram716
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram750
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram777
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram789
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram816
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram839
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.box17503_0_gram856

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box17503_0_gram59 : Tree 11 := .split 8 0xa28582a5a28582a5a28582a5a28582a5 1 8 (144368974824377) box17503_0_gram60 box17503_0_gram93
private theorem box17503_0_gram59_checked : box17503_0_gram59.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram58_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram59_run box17503_0_gram59_left_eq box17503_0_gram59_right_eq box17503_0_gram60_checked box17503_0_gram93_checked

def box17503_0_gram142 : Tree 11 := .split 1 0x8431 1 10 (64583784694397) box17503_0_gram143 box17503_0_gram164
private theorem box17503_0_gram142_checked : box17503_0_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram126_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram142_run box17503_0_gram142_left_eq box17503_0_gram142_right_eq box17503_0_gram143_checked box17503_0_gram164_checked

def box17503_0_gram126 : Tree 11 := .split 0 0x0 1 8 (144368974824377) box17503_0_gram127 box17503_0_gram142
private theorem box17503_0_gram126_checked : box17503_0_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram58_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram126_run box17503_0_gram126_left_eq box17503_0_gram126_right_eq box17503_0_gram127_checked box17503_0_gram142_checked

def box17503_0_gram58 : Tree 11 := .split 0 0x0 8 10 (-142622073275568) box17503_0_gram59 box17503_0_gram126
private theorem box17503_0_gram58_checked : box17503_0_gram58.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram58_run box17503_0_gram58_left_eq box17503_0_gram58_right_eq box17503_0_gram59_checked box17503_0_gram126_checked

def box17503_0_gram14 : Tree 11 := .split 0 0x0 1 10 (38571021834007) box17503_0_gram15 box17503_0_gram58
private theorem box17503_0_gram14_checked : box17503_0_gram14.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram14_run box17503_0_gram14_left_eq box17503_0_gram14_right_eq box17503_0_gram15_checked box17503_0_gram58_checked

def box17503_0_gram2 : Tree 11 := .split 0 0x0 1 8 (94090350652408) box17503_0_gram3 box17503_0_gram14
private theorem box17503_0_gram2_checked : box17503_0_gram2.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram2_run box17503_0_gram2_left_eq box17503_0_gram2_right_eq box17503_0_gram3_checked box17503_0_gram14_checked

def box17503_0_gram1 : Tree 11 := .split 0 0x0 8 10 (-90596547554788) box17503_0_gram2 box17503_0_gram203
private theorem box17503_0_gram1_checked : box17503_0_gram1.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram1_run box17503_0_gram1_left_eq box17503_0_gram1_right_eq box17503_0_gram2_checked box17503_0_gram203_checked

def box17503_0_gram288 : Tree 11 := .split 1 0xa041 8 10 (-142622073275568) box17503_0_gram289 box17503_0_gram304
private theorem box17503_0_gram288_checked : box17503_0_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram248_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram288_run box17503_0_gram288_left_eq box17503_0_gram288_right_eq box17503_0_gram289_checked box17503_0_gram304_checked

def box17503_0_gram248 : Tree 11 := .split 1 0x8731 1 10 (142622073275567) box17503_0_gram249 box17503_0_gram288
private theorem box17503_0_gram248_checked : box17503_0_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram247_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram248_run box17503_0_gram248_left_eq box17503_0_gram248_right_eq box17503_0_gram249_checked box17503_0_gram288_checked

def box17503_0_gram375 : Tree 11 := .split 0 0x0 1 10 (116609310415177) box17503_0_gram376 box17503_0_gram395
private theorem box17503_0_gram375_checked : box17503_0_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram374_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram375_run box17503_0_gram375_left_eq box17503_0_gram375_right_eq box17503_0_gram376_checked box17503_0_gram395_checked

def box17503_0_gram429 : Tree 11 := .split 0 0x0 8 10 (-116609310415178) box17503_0_gram430 box17503_0_gram449
private theorem box17503_0_gram429_checked : box17503_0_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram428_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram429_run box17503_0_gram429_left_eq box17503_0_gram429_right_eq box17503_0_gram430_checked box17503_0_gram449_checked

def box17503_0_gram428 : Tree 11 := .split 1 0x8431 1 10 (116609310415177) box17503_0_gram429 box17503_0_gram470
private theorem box17503_0_gram428_checked : box17503_0_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram374_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram428_run box17503_0_gram428_left_eq box17503_0_gram428_right_eq box17503_0_gram429_checked box17503_0_gram470_checked

def box17503_0_gram374 : Tree 11 := .split 0 0x0 1 8 (144368974824377) box17503_0_gram375 box17503_0_gram428
private theorem box17503_0_gram374_checked : box17503_0_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram336_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram374_run box17503_0_gram374_left_eq box17503_0_gram374_right_eq box17503_0_gram375_checked box17503_0_gram428_checked

def box17503_0_gram336 : Tree 11 := .split 0 0x0 8 10 (-142622073275568) box17503_0_gram337 box17503_0_gram374
private theorem box17503_0_gram336_checked : box17503_0_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram335_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram336_run box17503_0_gram336_left_eq box17503_0_gram336_right_eq box17503_0_gram337_checked box17503_0_gram374_checked

def box17503_0_gram502 : Tree 11 := .split 0 0x0 1 10 (168634836135957) box17503_0_gram503 box17503_0_gram532
private theorem box17503_0_gram502_checked : box17503_0_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram501_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram502_run box17503_0_gram502_left_eq box17503_0_gram502_right_eq box17503_0_gram503_checked box17503_0_gram532_checked

def box17503_0_gram501 : Tree 11 := .split 0 0x0 1 8 (144368974824377) box17503_0_gram502 box17503_0_gram543
private theorem box17503_0_gram501_checked : box17503_0_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram491_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram501_run box17503_0_gram501_left_eq box17503_0_gram501_right_eq box17503_0_gram502_checked box17503_0_gram543_checked

def box17503_0_gram491 : Tree 11 := .split 1 0xa041 8 10 (-142622073275568) box17503_0_gram492 box17503_0_gram501
private theorem box17503_0_gram491_checked : box17503_0_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram335_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram491_run box17503_0_gram491_left_eq box17503_0_gram491_right_eq box17503_0_gram492_checked box17503_0_gram501_checked

def box17503_0_gram335 : Tree 11 := .split 0 0x0 1 10 (142622073275567) box17503_0_gram336 box17503_0_gram491
private theorem box17503_0_gram335_checked : box17503_0_gram335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram247_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram335_run box17503_0_gram335_left_eq box17503_0_gram335_right_eq box17503_0_gram336_checked box17503_0_gram491_checked

def box17503_0_gram247 : Tree 11 := .split 2 0x82a5a285 1 8 (94090350652408) box17503_0_gram248 box17503_0_gram335
private theorem box17503_0_gram247_checked : box17503_0_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram246_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram247_run box17503_0_gram247_left_eq box17503_0_gram247_right_eq box17503_0_gram248_checked box17503_0_gram335_checked

def box17503_0_gram604 : Tree 11 := .split 1 0x8431 1 10 (116609310415177) box17503_0_gram605 box17503_0_gram622
private theorem box17503_0_gram604_checked : box17503_0_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram582_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram604_run box17503_0_gram604_left_eq box17503_0_gram604_right_eq box17503_0_gram605_checked box17503_0_gram622_checked

def box17503_0_gram582 : Tree 11 := .split 0 0x0 1 8 (144368974824377) box17503_0_gram583 box17503_0_gram604
private theorem box17503_0_gram582_checked : box17503_0_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram581_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram582_run box17503_0_gram582_left_eq box17503_0_gram582_right_eq box17503_0_gram583_checked box17503_0_gram604_checked

def box17503_0_gram581 : Tree 11 := .split 0 0x0 8 10 (-38571021834008) box17503_0_gram582 box17503_0_gram653
private theorem box17503_0_gram581_checked : box17503_0_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram580_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram581_run box17503_0_gram581_left_eq box17503_0_gram581_right_eq box17503_0_gram582_checked box17503_0_gram653_checked

def box17503_0_gram692 : Tree 11 := .split 0 0x0 1 10 (168634836135957) box17503_0_gram693 box17503_0_gram716
private theorem box17503_0_gram692_checked : box17503_0_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram691_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram692_run box17503_0_gram692_left_eq box17503_0_gram692_right_eq box17503_0_gram693_checked box17503_0_gram716_checked

def box17503_0_gram749 : Tree 11 := .split 1 0x8431 1 10 (168634836135957) box17503_0_gram750 box17503_0_gram777
private theorem box17503_0_gram749_checked : box17503_0_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram691_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram749_run box17503_0_gram749_left_eq box17503_0_gram749_right_eq box17503_0_gram750_checked box17503_0_gram777_checked

def box17503_0_gram691 : Tree 11 := .split 0 0x0 1 8 (144368974824377) box17503_0_gram692 box17503_0_gram749
private theorem box17503_0_gram691_checked : box17503_0_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram690_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram691_run box17503_0_gram691_left_eq box17503_0_gram691_right_eq box17503_0_gram692_checked box17503_0_gram749_checked

def box17503_0_gram815 : Tree 11 := .split 5 0x91a451a454a151a851a4 8 10 (-12558258973618) box17503_0_gram816 box17503_0_gram839
private theorem box17503_0_gram815_checked : box17503_0_gram815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram814_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram815_run box17503_0_gram815_left_eq box17503_0_gram815_right_eq box17503_0_gram816_checked box17503_0_gram839_checked

def box17503_0_gram814 : Tree 11 := .split 0 0x0 1 10 (168634836135957) box17503_0_gram815 box17503_0_gram856
private theorem box17503_0_gram814_checked : box17503_0_gram814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram788_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram814_run box17503_0_gram814_left_eq box17503_0_gram814_right_eq box17503_0_gram815_checked box17503_0_gram856_checked

def box17503_0_gram788 : Tree 11 := .split 0 0x0 1 8 (144368974824377) box17503_0_gram789 box17503_0_gram814
private theorem box17503_0_gram788_checked : box17503_0_gram788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram690_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram788_run box17503_0_gram788_left_eq box17503_0_gram788_right_eq box17503_0_gram789_checked box17503_0_gram814_checked

def box17503_0_gram690 : Tree 11 := .split 1 0xa041 8 10 (-38571021834008) box17503_0_gram691 box17503_0_gram788
private theorem box17503_0_gram690_checked : box17503_0_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram580_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram690_run box17503_0_gram690_left_eq box17503_0_gram690_right_eq box17503_0_gram691_checked box17503_0_gram788_checked

def box17503_0_gram580 : Tree 11 := .split 0 0x0 1 10 (142622073275567) box17503_0_gram581 box17503_0_gram690
private theorem box17503_0_gram580_checked : box17503_0_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram552_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram580_run box17503_0_gram580_left_eq box17503_0_gram580_right_eq box17503_0_gram581_checked box17503_0_gram690_checked

def box17503_0_gram552 : Tree 11 := .split 0 0x0 1 8 (94090350652408) box17503_0_gram553 box17503_0_gram580
private theorem box17503_0_gram552_checked : box17503_0_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram246_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram552_run box17503_0_gram552_left_eq box17503_0_gram552_right_eq box17503_0_gram553_checked box17503_0_gram580_checked

def box17503_0_gram246 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-90596547554788) box17503_0_gram247 box17503_0_gram552
private theorem box17503_0_gram246_checked : box17503_0_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram246_run box17503_0_gram246_left_eq box17503_0_gram246_right_eq box17503_0_gram247_checked box17503_0_gram552_checked

def box17503_0_gram0 : Tree 11 := .split 12 0x403121306120321021303210213032102130321021303210 1 10 (90596547554787) box17503_0_gram1 box17503_0_gram246
private theorem box17503_0_gram0_checked : box17503_0_gram0.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_start = true :=
  Tree.checkToFrom_split_eq box17503_0_gram0_run box17503_0_gram0_left_eq box17503_0_gram0_right_eq box17503_0_gram1_checked box17503_0_gram246_checked

def box17503_0 : CoherenceTree 11 := .box box17503_0_gram0

theorem box17503_0_checked : box17503_0.withAngles row17503Pattern row17503Orientation.signs row17503Cuts
    (fun _ _ => false) (194217733930352, 194647598996347) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17503Pattern) (s := row17503Orientation.signs) (cuts := row17503Cuts)
    (finish := (fun _ _ => false)) (b := (194217733930352, 194647598996347)) (t := box17503_0_gram0)
    box17503_0_start_eq box17503_0_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
