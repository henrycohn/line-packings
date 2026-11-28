module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram160
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram173
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram198
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram222
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram255
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram274
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram311
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram360
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram365
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram398
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram443
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram450
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram466
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram509
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram550
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram553
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram593
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram626
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram653
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram681
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram710
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram742
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram764
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram774
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram801
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram810
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram843
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram847
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram878
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram899
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram902
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram933
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram991
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.box12112_23_gram1010

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_23_gram91 : Tree 12 := .split 1 0x6032 3 6 (-52174765499981) box12112_23_gram92 box12112_23_gram111
private theorem box12112_23_gram91_checked : box12112_23_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram90_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram91_run box12112_23_gram91_left_eq box12112_23_gram91_right_eq box12112_23_gram92_checked box12112_23_gram111_checked

def box12112_23_gram90 : Tree 12 := .split 0 0x0 2 3 (51915698231052) box12112_23_gram91 box12112_23_gram160
private theorem box12112_23_gram90_checked : box12112_23_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram76_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram90_run box12112_23_gram90_left_eq box12112_23_gram90_right_eq box12112_23_gram91_checked box12112_23_gram160_checked

def box12112_23_gram76 : Tree 12 := .split 0 0x0 2 8 (-162033412106267) box12112_23_gram77 box12112_23_gram90
private theorem box12112_23_gram76_checked : box12112_23_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram75_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram76_run box12112_23_gram76_left_eq box12112_23_gram76_right_eq box12112_23_gram77_checked box12112_23_gram90_checked

def box12112_23_gram172 : Tree 12 := .split 0 0x0 3 6 (-4830060132401) box12112_23_gram173 box12112_23_gram198
private theorem box12112_23_gram172_checked : box12112_23_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram171_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram172_run box12112_23_gram172_left_eq box12112_23_gram172_right_eq box12112_23_gram173_checked box12112_23_gram198_checked

def box12112_23_gram221 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-139903880076991) box12112_23_gram222 box12112_23_gram255
private theorem box12112_23_gram221_checked : box12112_23_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram220_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram221_run box12112_23_gram221_left_eq box12112_23_gram221_right_eq box12112_23_gram222_checked box12112_23_gram255_checked

def box12112_23_gram220 : Tree 12 := .split 1 0x2130 3 6 (-4830060132401) box12112_23_gram221 box12112_23_gram274
private theorem box12112_23_gram220_checked : box12112_23_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram219_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram220_run box12112_23_gram220_left_eq box12112_23_gram220_right_eq box12112_23_gram221_checked box12112_23_gram274_checked

def box12112_23_gram219 : Tree 12 := .split 0 0x0 2 3 (51915698231052) box12112_23_gram220 box12112_23_gram311
private theorem box12112_23_gram219_checked : box12112_23_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram171_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram219_run box12112_23_gram219_left_eq box12112_23_gram219_right_eq box12112_23_gram220_checked box12112_23_gram311_checked

def box12112_23_gram171 : Tree 12 := .split 1 0x6130 2 8 (-162676291391896) box12112_23_gram172 box12112_23_gram219
private theorem box12112_23_gram171_checked : box12112_23_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram75_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram171_run box12112_23_gram171_left_eq box12112_23_gram171_right_eq box12112_23_gram172_checked box12112_23_gram219_checked

def box12112_23_gram75 : Tree 12 := .split 1 0x6032 3 6 (-28502412816191) box12112_23_gram76 box12112_23_gram171
private theorem box12112_23_gram75_checked : box12112_23_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram74_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram75_run box12112_23_gram75_left_eq box12112_23_gram75_right_eq box12112_23_gram76_checked box12112_23_gram171_checked

def box12112_23_gram74 : Tree 12 := .split 0 0x0 2 3 (77789572959643) box12112_23_gram75 box12112_23_gram360
private theorem box12112_23_gram74_checked : box12112_23_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram73_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram74_run box12112_23_gram74_left_eq box12112_23_gram74_right_eq box12112_23_gram75_checked box12112_23_gram360_checked

def box12112_23_gram364 : Tree 12 := .split 0 0x0 2 3 (58005080364761) box12112_23_gram365 box12112_23_gram398
private theorem box12112_23_gram364_checked : box12112_23_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram363_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram364_run box12112_23_gram364_left_eq box12112_23_gram364_right_eq box12112_23_gram365_checked box12112_23_gram398_checked

def box12112_23_gram363 : Tree 12 := .split 2 0xb2637263 2 8 (-71586646132274) box12112_23_gram364 box12112_23_gram443
private theorem box12112_23_gram363_checked : box12112_23_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram362_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram363_run box12112_23_gram363_left_eq box12112_23_gram363_right_eq box12112_23_gram364_checked box12112_23_gram443_checked

def box12112_23_gram465 : Tree 12 := .split 2 0x61306032 3 6 (-4830060132401) box12112_23_gram466 box12112_23_gram509
private theorem box12112_23_gram465_checked : box12112_23_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram449_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram465_run box12112_23_gram465_left_eq box12112_23_gram465_right_eq box12112_23_gram466_checked box12112_23_gram509_checked

def box12112_23_gram449 : Tree 12 := .split 0 0x0 2 3 (58005080364761) box12112_23_gram450 box12112_23_gram465
private theorem box12112_23_gram449_checked : box12112_23_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram448_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram449_run box12112_23_gram449_left_eq box12112_23_gram449_right_eq box12112_23_gram450_checked box12112_23_gram465_checked

def box12112_23_gram448 : Tree 12 := .split 1 0x6130 2 8 (-71586646132274) box12112_23_gram449 box12112_23_gram550
private theorem box12112_23_gram448_checked : box12112_23_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram362_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram448_run box12112_23_gram448_left_eq box12112_23_gram448_right_eq box12112_23_gram449_checked box12112_23_gram550_checked

def box12112_23_gram362 : Tree 12 := .split 1 0x6032 3 6 (-28502412816191) box12112_23_gram363 box12112_23_gram448
private theorem box12112_23_gram362_checked : box12112_23_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram361_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram362_run box12112_23_gram362_left_eq box12112_23_gram362_right_eq box12112_23_gram363_checked box12112_23_gram448_checked

def box12112_23_gram361 : Tree 12 := .split 1 0x4285 2 3 (89968337227060) box12112_23_gram362 box12112_23_gram553
private theorem box12112_23_gram361_checked : box12112_23_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram73_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram361_run box12112_23_gram361_left_eq box12112_23_gram361_right_eq box12112_23_gram362_checked box12112_23_gram553_checked

def box12112_23_gram73 : Tree 12 := .split 0 0x0 2 8 (-117131468762085) box12112_23_gram74 box12112_23_gram361
private theorem box12112_23_gram73_checked : box12112_23_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram73_run box12112_23_gram73_left_eq box12112_23_gram73_right_eq box12112_23_gram74_checked box12112_23_gram361_checked

def box12112_23_gram1 : Tree 12 := .split 0 0x0 3 6 (-75847118183770) box12112_23_gram2 box12112_23_gram73
private theorem box12112_23_gram1_checked : box12112_23_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram1_run box12112_23_gram1_left_eq box12112_23_gram1_right_eq box12112_23_gram2_checked box12112_23_gram73_checked

def box12112_23_gram625 : Tree 12 := .split 1 0x2130 3 6 (42514645235178) box12112_23_gram626 box12112_23_gram653
private theorem box12112_23_gram625_checked : box12112_23_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram624_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram625_run box12112_23_gram625_left_eq box12112_23_gram625_right_eq box12112_23_gram626_checked box12112_23_gram653_checked

def box12112_23_gram680 : Tree 12 := .split 3 0x728342532130 3 6 (42514645235178) box12112_23_gram681 box12112_23_gram710
private theorem box12112_23_gram680_checked : box12112_23_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram624_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram680_run box12112_23_gram680_left_eq box12112_23_gram680_right_eq box12112_23_gram681_checked box12112_23_gram710_checked

def box12112_23_gram624 : Tree 12 := .split 0 0x0 2 3 (51915698231052) box12112_23_gram625 box12112_23_gram680
private theorem box12112_23_gram624_checked : box12112_23_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram592_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram624_run box12112_23_gram624_left_eq box12112_23_gram624_right_eq box12112_23_gram625_checked box12112_23_gram680_checked

def box12112_23_gram592 : Tree 12 := .split 2 0x61306032 2 8 (-162676291391896) box12112_23_gram593 box12112_23_gram624
private theorem box12112_23_gram592_checked : box12112_23_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram591_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram592_run box12112_23_gram592_left_eq box12112_23_gram592_right_eq box12112_23_gram593_checked box12112_23_gram624_checked

def box12112_23_gram773 : Tree 12 := .split 1 0x2130 3 6 (89859350602758) box12112_23_gram774 box12112_23_gram801
private theorem box12112_23_gram773_checked : box12112_23_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram763_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram773_run box12112_23_gram773_left_eq box12112_23_gram773_right_eq box12112_23_gram774_checked box12112_23_gram801_checked

def box12112_23_gram763 : Tree 12 := .split 1 0x6582 2 3 (51915698231052) box12112_23_gram764 box12112_23_gram773
private theorem box12112_23_gram763_checked : box12112_23_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram741_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram763_run box12112_23_gram763_left_eq box12112_23_gram763_right_eq box12112_23_gram764_checked box12112_23_gram773_checked

def box12112_23_gram741 : Tree 12 := .split 1 0x6130 2 8 (-162676291391896) box12112_23_gram742 box12112_23_gram763
private theorem box12112_23_gram741_checked : box12112_23_gram741.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram591_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram741_run box12112_23_gram741_left_eq box12112_23_gram741_right_eq box12112_23_gram742_checked box12112_23_gram763_checked

def box12112_23_gram591 : Tree 12 := .split 0 0x0 3 6 (66186997918968) box12112_23_gram592 box12112_23_gram741
private theorem box12112_23_gram591_checked : box12112_23_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram590_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram591_run box12112_23_gram591_left_eq box12112_23_gram591_right_eq box12112_23_gram592_checked box12112_23_gram741_checked

def box12112_23_gram590 : Tree 12 := .split 0 0x0 2 3 (77789572959643) box12112_23_gram591 box12112_23_gram810
private theorem box12112_23_gram590_checked : box12112_23_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram589_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram590_run box12112_23_gram590_left_eq box12112_23_gram590_right_eq box12112_23_gram591_checked box12112_23_gram810_checked

def box12112_23_gram846 : Tree 12 := .split 0 0x0 3 6 (42514645235178) box12112_23_gram847 box12112_23_gram878
private theorem box12112_23_gram846_checked : box12112_23_gram846.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram842_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram846_run box12112_23_gram846_left_eq box12112_23_gram846_right_eq box12112_23_gram847_checked box12112_23_gram878_checked

def box12112_23_gram842 : Tree 12 := .split 0 0x0 2 3 (58090224044426) box12112_23_gram843 box12112_23_gram846
private theorem box12112_23_gram842_checked : box12112_23_gram842.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram841_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram842_run box12112_23_gram842_left_eq box12112_23_gram842_right_eq box12112_23_gram843_checked box12112_23_gram846_checked

def box12112_23_gram841 : Tree 12 := .split 2 0x61306032 2 8 (-71586646132274) box12112_23_gram842 box12112_23_gram899
private theorem box12112_23_gram841_checked : box12112_23_gram841.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram840_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram841_run box12112_23_gram841_left_eq box12112_23_gram841_right_eq box12112_23_gram842_checked box12112_23_gram899_checked

def box12112_23_gram840 : Tree 12 := .split 0 0x0 3 6 (66186997918968) box12112_23_gram841 box12112_23_gram902
private theorem box12112_23_gram840_checked : box12112_23_gram840.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram839_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram840_run box12112_23_gram840_left_eq box12112_23_gram840_right_eq box12112_23_gram841_checked box12112_23_gram902_checked

def box12112_23_gram839 : Tree 12 := .split 1 0x4285 2 3 (90138624586391) box12112_23_gram840 box12112_23_gram933
private theorem box12112_23_gram839_checked : box12112_23_gram839.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram589_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram839_run box12112_23_gram839_left_eq box12112_23_gram839_right_eq box12112_23_gram840_checked box12112_23_gram933_checked

def box12112_23_gram589 : Tree 12 := .split 1 0x8673 2 8 (-117131468762085) box12112_23_gram590 box12112_23_gram839
private theorem box12112_23_gram589_checked : box12112_23_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram588_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram589_run box12112_23_gram589_left_eq box12112_23_gram589_right_eq box12112_23_gram590_checked box12112_23_gram839_checked

def box12112_23_gram990 : Tree 12 := .split 0 0x0 2 8 (-117131468762085) box12112_23_gram991 box12112_23_gram1010
private theorem box12112_23_gram990_checked : box12112_23_gram990.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram588_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram990_run box12112_23_gram990_left_eq box12112_23_gram990_right_eq box12112_23_gram991_checked box12112_23_gram1010_checked

def box12112_23_gram588 : Tree 12 := .split 0 0x0 3 6 (113531703286548) box12112_23_gram589 box12112_23_gram990
private theorem box12112_23_gram588_checked : box12112_23_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram588_run box12112_23_gram588_left_eq box12112_23_gram588_right_eq box12112_23_gram589_checked box12112_23_gram990_checked

def box12112_23_gram0 : Tree 12 := .split 5 0x3210b387b89740316320 3 6 (18842292551389) box12112_23_gram1 box12112_23_gram588
private theorem box12112_23_gram0_checked : box12112_23_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_start = true :=
  Tree.checkToFrom_split_eq box12112_23_gram0_run box12112_23_gram0_left_eq box12112_23_gram0_right_eq box12112_23_gram1_checked box12112_23_gram588_checked

def box12112_23 : CoherenceTree 12 := .box box12112_23_gram0

theorem box12112_23_checked : box12112_23.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (208036396068240, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (208036396068240, 208221114021707)) (t := box12112_23_gram0)
    box12112_23_start_eq box12112_23_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
