module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram120
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram168
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram180
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram226
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram265
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram284
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram327
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram378
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram383
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram418
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram465
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram476
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram492
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram537
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram578
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram581
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram621
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram654
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram683
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram715
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram744
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram778
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram800
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram810
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram839
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram848
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram883
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram887
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram924
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram947
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram950
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram981
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram1041
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.box12112_24_gram1062

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_24_gram119 : Tree 12 := .split 6 0x726351635162653261326130 2 8 (-139593727438259) box12112_24_gram120 box12112_24_gram149
private theorem box12112_24_gram119_checked : box12112_24_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram99_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram119_run box12112_24_gram119_left_eq box12112_24_gram119_right_eq box12112_24_gram120_checked box12112_24_gram149_checked

def box12112_24_gram99 : Tree 12 := .split 2 0x60322130 3 6 (-51665818543026) box12112_24_gram100 box12112_24_gram119
private theorem box12112_24_gram99_checked : box12112_24_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram98_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram99_run box12112_24_gram99_left_eq box12112_24_gram99_right_eq box12112_24_gram100_checked box12112_24_gram119_checked

def box12112_24_gram98 : Tree 12 := .split 0 0x0 2 3 (52186873735377) box12112_24_gram99 box12112_24_gram168
private theorem box12112_24_gram98_checked : box12112_24_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram82_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram98_run box12112_24_gram98_left_eq box12112_24_gram98_right_eq box12112_24_gram99_checked box12112_24_gram168_checked

def box12112_24_gram82 : Tree 12 := .split 0 0x0 2 8 (-161690458146702) box12112_24_gram83 box12112_24_gram98
private theorem box12112_24_gram82_checked : box12112_24_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram81_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram82_run box12112_24_gram82_left_eq box12112_24_gram82_right_eq box12112_24_gram83_checked box12112_24_gram98_checked

def box12112_24_gram225 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-140224205541156) box12112_24_gram226 box12112_24_gram265
private theorem box12112_24_gram225_checked : box12112_24_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram224_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram225_run box12112_24_gram225_left_eq box12112_24_gram225_right_eq box12112_24_gram226_checked box12112_24_gram265_checked

def box12112_24_gram224 : Tree 12 := .split 1 0x2130 3 6 (-4380063903354) box12112_24_gram225 box12112_24_gram284
private theorem box12112_24_gram224_checked : box12112_24_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram223_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram224_run box12112_24_gram224_left_eq box12112_24_gram224_right_eq box12112_24_gram225_checked box12112_24_gram284_checked

def box12112_24_gram223 : Tree 12 := .split 0 0x0 2 3 (52186873735377) box12112_24_gram224 box12112_24_gram327
private theorem box12112_24_gram223_checked : box12112_24_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram179_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram223_run box12112_24_gram223_left_eq box12112_24_gram223_right_eq box12112_24_gram224_checked box12112_24_gram327_checked

def box12112_24_gram179 : Tree 12 := .split 1 0x6130 2 8 (-162951414352495) box12112_24_gram180 box12112_24_gram223
private theorem box12112_24_gram179_checked : box12112_24_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram81_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram179_run box12112_24_gram179_left_eq box12112_24_gram179_right_eq box12112_24_gram180_checked box12112_24_gram223_checked

def box12112_24_gram81 : Tree 12 := .split 1 0x6032 3 6 (-28022941223190) box12112_24_gram82 box12112_24_gram179
private theorem box12112_24_gram81_checked : box12112_24_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram80_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram81_run box12112_24_gram81_left_eq box12112_24_gram81_right_eq box12112_24_gram82_checked box12112_24_gram179_checked

def box12112_24_gram80 : Tree 12 := .split 1 0x3280 2 3 (77785585986296) box12112_24_gram81 box12112_24_gram378
private theorem box12112_24_gram80_checked : box12112_24_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram79_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram80_run box12112_24_gram80_left_eq box12112_24_gram80_right_eq box12112_24_gram81_checked box12112_24_gram378_checked

def box12112_24_gram382 : Tree 12 := .split 0 0x0 2 3 (58483156332686) box12112_24_gram383 box12112_24_gram418
private theorem box12112_24_gram382_checked : box12112_24_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram381_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram382_run box12112_24_gram382_left_eq box12112_24_gram382_right_eq box12112_24_gram383_checked box12112_24_gram418_checked

def box12112_24_gram381 : Tree 12 := .split 2 0xb2637263 2 8 (-72042579107137) box12112_24_gram382 box12112_24_gram465
private theorem box12112_24_gram381_checked : box12112_24_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram380_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram381_run box12112_24_gram381_left_eq box12112_24_gram381_right_eq box12112_24_gram382_checked box12112_24_gram465_checked

def box12112_24_gram491 : Tree 12 := .split 2 0x61306032 3 6 (-4380063903354) box12112_24_gram492 box12112_24_gram537
private theorem box12112_24_gram491_checked : box12112_24_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram475_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram491_run box12112_24_gram491_left_eq box12112_24_gram491_right_eq box12112_24_gram492_checked box12112_24_gram537_checked

def box12112_24_gram475 : Tree 12 := .split 0 0x0 2 3 (58483156332686) box12112_24_gram476 box12112_24_gram491
private theorem box12112_24_gram475_checked : box12112_24_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram474_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram475_run box12112_24_gram475_left_eq box12112_24_gram475_right_eq box12112_24_gram476_checked box12112_24_gram491_checked

def box12112_24_gram474 : Tree 12 := .split 2 0x65326130 2 8 (-72042579107137) box12112_24_gram475 box12112_24_gram578
private theorem box12112_24_gram474_checked : box12112_24_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram380_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram474_run box12112_24_gram474_left_eq box12112_24_gram474_right_eq box12112_24_gram475_checked box12112_24_gram578_checked

def box12112_24_gram380 : Tree 12 := .split 1 0x6032 3 6 (-28022941223190) box12112_24_gram381 box12112_24_gram474
private theorem box12112_24_gram380_checked : box12112_24_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram379_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram380_run box12112_24_gram380_left_eq box12112_24_gram380_right_eq box12112_24_gram381_checked box12112_24_gram474_checked

def box12112_24_gram379 : Tree 12 := .split 1 0x4285 2 3 (90378151180915) box12112_24_gram380 box12112_24_gram581
private theorem box12112_24_gram379_checked : box12112_24_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram79_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram379_run box12112_24_gram379_left_eq box12112_24_gram379_right_eq box12112_24_gram380_checked box12112_24_gram581_checked

def box12112_24_gram79 : Tree 12 := .split 0 0x0 2 8 (-117496996729816) box12112_24_gram80 box12112_24_gram379
private theorem box12112_24_gram79_checked : box12112_24_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram79_run box12112_24_gram79_left_eq box12112_24_gram79_right_eq box12112_24_gram80_checked box12112_24_gram379_checked

def box12112_24_gram1 : Tree 12 := .split 0 0x0 3 6 (-75308695862862) box12112_24_gram2 box12112_24_gram79
private theorem box12112_24_gram1_checked : box12112_24_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1_run box12112_24_gram1_left_eq box12112_24_gram1_right_eq box12112_24_gram2_checked box12112_24_gram79_checked

def box12112_24_gram653 : Tree 12 := .split 1 0x2130 3 6 (42905690736319) box12112_24_gram654 box12112_24_gram683
private theorem box12112_24_gram653_checked : box12112_24_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram652_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram653_run box12112_24_gram653_left_eq box12112_24_gram653_right_eq box12112_24_gram654_checked box12112_24_gram683_checked

def box12112_24_gram714 : Tree 12 := .split 3 0x728342532130 3 6 (42905690736319) box12112_24_gram715 box12112_24_gram744
private theorem box12112_24_gram714_checked : box12112_24_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram652_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram714_run box12112_24_gram714_left_eq box12112_24_gram714_right_eq box12112_24_gram715_checked box12112_24_gram744_checked

def box12112_24_gram652 : Tree 12 := .split 0 0x0 2 3 (52186873735377) box12112_24_gram653 box12112_24_gram714
private theorem box12112_24_gram652_checked : box12112_24_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram620_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram652_run box12112_24_gram652_left_eq box12112_24_gram652_right_eq box12112_24_gram653_checked box12112_24_gram714_checked

def box12112_24_gram620 : Tree 12 := .split 2 0x61306032 2 8 (-162951414352495) box12112_24_gram621 box12112_24_gram652
private theorem box12112_24_gram620_checked : box12112_24_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram619_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram620_run box12112_24_gram620_left_eq box12112_24_gram620_right_eq box12112_24_gram621_checked box12112_24_gram652_checked

def box12112_24_gram809 : Tree 12 := .split 1 0x2130 3 6 (90191445375991) box12112_24_gram810 box12112_24_gram839
private theorem box12112_24_gram809_checked : box12112_24_gram809.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram799_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram809_run box12112_24_gram809_left_eq box12112_24_gram809_right_eq box12112_24_gram810_checked box12112_24_gram839_checked

def box12112_24_gram799 : Tree 12 := .split 1 0x6582 2 3 (52186873735377) box12112_24_gram800 box12112_24_gram809
private theorem box12112_24_gram799_checked : box12112_24_gram799.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram777_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram799_run box12112_24_gram799_left_eq box12112_24_gram799_right_eq box12112_24_gram800_checked box12112_24_gram809_checked

def box12112_24_gram777 : Tree 12 := .split 1 0x6130 2 8 (-162951414352495) box12112_24_gram778 box12112_24_gram799
private theorem box12112_24_gram777_checked : box12112_24_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram619_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram777_run box12112_24_gram777_left_eq box12112_24_gram777_right_eq box12112_24_gram778_checked box12112_24_gram799_checked

def box12112_24_gram619 : Tree 12 := .split 0 0x0 3 6 (66548568056155) box12112_24_gram620 box12112_24_gram777
private theorem box12112_24_gram619_checked : box12112_24_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram618_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram619_run box12112_24_gram619_left_eq box12112_24_gram619_right_eq box12112_24_gram620_checked box12112_24_gram777_checked

def box12112_24_gram618 : Tree 12 := .split 0 0x0 2 3 (77785585986296) box12112_24_gram619 box12112_24_gram848
private theorem box12112_24_gram618_checked : box12112_24_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram617_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram618_run box12112_24_gram618_left_eq box12112_24_gram618_right_eq box12112_24_gram619_checked box12112_24_gram848_checked

def box12112_24_gram886 : Tree 12 := .split 0 0x0 3 6 (42905690736319) box12112_24_gram887 box12112_24_gram924
private theorem box12112_24_gram886_checked : box12112_24_gram886.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram882_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram886_run box12112_24_gram886_left_eq box12112_24_gram886_right_eq box12112_24_gram887_checked box12112_24_gram924_checked

def box12112_24_gram882 : Tree 12 := .split 0 0x0 2 3 (58568422174871) box12112_24_gram883 box12112_24_gram886
private theorem box12112_24_gram882_checked : box12112_24_gram882.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram881_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram882_run box12112_24_gram882_left_eq box12112_24_gram882_right_eq box12112_24_gram883_checked box12112_24_gram886_checked

def box12112_24_gram881 : Tree 12 := .split 2 0x61306032 2 8 (-72042579107137) box12112_24_gram882 box12112_24_gram947
private theorem box12112_24_gram881_checked : box12112_24_gram881.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram880_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram881_run box12112_24_gram881_left_eq box12112_24_gram881_right_eq box12112_24_gram882_checked box12112_24_gram947_checked

def box12112_24_gram880 : Tree 12 := .split 0 0x0 3 6 (66548568056155) box12112_24_gram881 box12112_24_gram950
private theorem box12112_24_gram880_checked : box12112_24_gram880.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram879_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram880_run box12112_24_gram880_left_eq box12112_24_gram880_right_eq box12112_24_gram881_checked box12112_24_gram950_checked

def box12112_24_gram879 : Tree 12 := .split 1 0x4285 2 3 (90548682865285) box12112_24_gram880 box12112_24_gram981
private theorem box12112_24_gram879_checked : box12112_24_gram879.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram617_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram879_run box12112_24_gram879_left_eq box12112_24_gram879_right_eq box12112_24_gram880_checked box12112_24_gram981_checked

def box12112_24_gram617 : Tree 12 := .split 1 0x8673 2 8 (-117496996729816) box12112_24_gram618 box12112_24_gram879
private theorem box12112_24_gram617_checked : box12112_24_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram616_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram617_run box12112_24_gram617_left_eq box12112_24_gram617_right_eq box12112_24_gram618_checked box12112_24_gram879_checked

def box12112_24_gram1040 : Tree 12 := .split 0 0x0 2 8 (-117496996729816) box12112_24_gram1041 box12112_24_gram1062
private theorem box12112_24_gram1040_checked : box12112_24_gram1040.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram616_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram1040_run box12112_24_gram1040_left_eq box12112_24_gram1040_right_eq box12112_24_gram1041_checked box12112_24_gram1062_checked

def box12112_24_gram616 : Tree 12 := .split 0 0x0 3 6 (113834322695828) box12112_24_gram617 box12112_24_gram1040
private theorem box12112_24_gram616_checked : box12112_24_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram616_run box12112_24_gram616_left_eq box12112_24_gram616_right_eq box12112_24_gram617_checked box12112_24_gram1040_checked

def box12112_24_gram0 : Tree 12 := .split 5 0x3210b387b89740316320 3 6 (19262813416483) box12112_24_gram1 box12112_24_gram616
private theorem box12112_24_gram0_checked : box12112_24_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_start = true :=
  Tree.checkToFrom_split_eq box12112_24_gram0_run box12112_24_gram0_left_eq box12112_24_gram0_right_eq box12112_24_gram1_checked box12112_24_gram616_checked

def box12112_24 : CoherenceTree 12 := .box box12112_24_gram0

theorem box12112_24_checked : box12112_24.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (208221114021707, 208405831975173) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208405831975173)) (t := box12112_24_gram0)
    box12112_24_start_eq box12112_24_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
