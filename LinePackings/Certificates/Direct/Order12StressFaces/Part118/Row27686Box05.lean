module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram162
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram208
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram216
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram238
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram261
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram277
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram284
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram299
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram307
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram356
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram402
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram432
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram443
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram461
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram498
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram515
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram535
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram555
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram561
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram576
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram600
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram617
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram632
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram664
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram683
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram700
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram716
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram739
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram746
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram760
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram789
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram802
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram818
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram843
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram857
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram878
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram889
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram900
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram903
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram913
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram920
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram935
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram946
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram951
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.box27686_5_gram952

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27686_5_gram112 : Tree 12 := .split 0 0x0 1 10 (157744806918971) box27686_5_gram113 box27686_5_gram142
private theorem box27686_5_gram112_checked : box27686_5_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram94_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram112_run box27686_5_gram112_left_eq box27686_5_gram112_right_eq box27686_5_gram113_checked box27686_5_gram142_checked

def box27686_5_gram94 : Tree 12 := .split 0 0x0 1 7 (-157744806918971) box27686_5_gram95 box27686_5_gram112
private theorem box27686_5_gram94_checked : box27686_5_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram76_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram94_run box27686_5_gram94_left_eq box27686_5_gram94_right_eq box27686_5_gram95_checked box27686_5_gram112_checked

def box27686_5_gram76 : Tree 12 := .split 0 0x0 3 7 (-36904391749667) box27686_5_gram77 box27686_5_gram94
private theorem box27686_5_gram76_checked : box27686_5_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram76_run box27686_5_gram76_left_eq box27686_5_gram76_right_eq box27686_5_gram77_checked box27686_5_gram94_checked

def box27686_5_gram20 : Tree 12 := .split 1 0x9174 1 10 (110593422978630) box27686_5_gram21 box27686_5_gram76
private theorem box27686_5_gram20_checked : box27686_5_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram20_run box27686_5_gram20_left_eq box27686_5_gram20_right_eq box27686_5_gram21_checked box27686_5_gram76_checked

def box27686_5_gram237 : Tree 12 := .split 0 0x0 1 7 (-87017731008460) box27686_5_gram238 box27686_5_gram261
private theorem box27686_5_gram237_checked : box27686_5_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram215_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram237_run box27686_5_gram237_left_eq box27686_5_gram237_right_eq box27686_5_gram238_checked box27686_5_gram261_checked

def box27686_5_gram215 : Tree 12 := .split 3 0x4375547175a1 3 7 (-12724333488769) box27686_5_gram216 box27686_5_gram237
private theorem box27686_5_gram215_checked : box27686_5_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram214_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram215_run box27686_5_gram215_left_eq box27686_5_gram215_right_eq box27686_5_gram216_checked box27686_5_gram237_checked

def box27686_5_gram276 : Tree 12 := .split 4 0x4375547175a3a351 3 7 (-12724333488769) box27686_5_gram277 box27686_5_gram284
private theorem box27686_5_gram276_checked : box27686_5_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram214_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram276_run box27686_5_gram276_left_eq box27686_5_gram276_right_eq box27686_5_gram277_checked box27686_5_gram284_checked

def box27686_5_gram214 : Tree 12 := .split 0 0x0 1 10 (157744806918971) box27686_5_gram215 box27686_5_gram276
private theorem box27686_5_gram214_checked : box27686_5_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram213_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram214_run box27686_5_gram214_left_eq box27686_5_gram214_right_eq box27686_5_gram215_checked box27686_5_gram276_checked

def box27686_5_gram213 : Tree 12 := .split 1 0x7032 1 7 (-63442039038289) box27686_5_gram214 box27686_5_gram299
private theorem box27686_5_gram213_checked : box27686_5_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram207_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram213_run box27686_5_gram213_left_eq box27686_5_gram213_right_eq box27686_5_gram214_checked box27686_5_gram299_checked

def box27686_5_gram207 : Tree 12 := .split 0 0x0 3 7 (-36904391749667) box27686_5_gram208 box27686_5_gram213
private theorem box27686_5_gram207_checked : box27686_5_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram161_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram207_run box27686_5_gram207_left_eq box27686_5_gram207_right_eq box27686_5_gram208_checked box27686_5_gram213_checked

def box27686_5_gram161 : Tree 12 := .split 0 0x0 1 10 (110593422978630) box27686_5_gram162 box27686_5_gram207
private theorem box27686_5_gram161_checked : box27686_5_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram161_run box27686_5_gram161_left_eq box27686_5_gram161_right_eq box27686_5_gram162_checked box27686_5_gram207_checked

def box27686_5_gram19 : Tree 12 := .split 0 0x0 1 7 (-110593422978630) box27686_5_gram20 box27686_5_gram161
private theorem box27686_5_gram19_checked : box27686_5_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram19_run box27686_5_gram19_left_eq box27686_5_gram19_right_eq box27686_5_gram20_checked box27686_5_gram161_checked

def box27686_5_gram1 : Tree 12 := .split 0 0x0 3 7 (-85264508271462) box27686_5_gram2 box27686_5_gram19
private theorem box27686_5_gram1_checked : box27686_5_gram1.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram1_run box27686_5_gram1_left_eq box27686_5_gram1_right_eq box27686_5_gram2_checked box27686_5_gram19_checked

def box27686_5_gram306 : Tree 12 := .split 2 0x91747531 1 10 (110593422978630) box27686_5_gram307 box27686_5_gram356
private theorem box27686_5_gram306_checked : box27686_5_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram305_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram306_run box27686_5_gram306_left_eq box27686_5_gram306_right_eq box27686_5_gram307_checked box27686_5_gram356_checked

def box27686_5_gram431 : Tree 12 := .split 5 0x21307032327070327031 1 10 (63442039038289) box27686_5_gram432 box27686_5_gram443
private theorem box27686_5_gram431_checked : box27686_5_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram401_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram431_run box27686_5_gram431_left_eq box27686_5_gram431_right_eq box27686_5_gram432_checked box27686_5_gram443_checked

def box27686_5_gram401 : Tree 12 := .split 0 0x0 1 7 (-63442039038289) box27686_5_gram402 box27686_5_gram431
private theorem box27686_5_gram401_checked : box27686_5_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram400_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram401_run box27686_5_gram401_left_eq box27686_5_gram401_right_eq box27686_5_gram402_checked box27686_5_gram431_checked

def box27686_5_gram497 : Tree 12 := .split 1 0x87a1 3 7 (83995899554822) box27686_5_gram498 box27686_5_gram515
private theorem box27686_5_gram497_checked : box27686_5_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram496_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram497_run box27686_5_gram497_left_eq box27686_5_gram497_right_eq box27686_5_gram498_checked box27686_5_gram515_checked

def box27686_5_gram560 : Tree 12 := .split 0 0x0 1 10 (87017731008459) box27686_5_gram561 box27686_5_gram576
private theorem box27686_5_gram560_checked : box27686_5_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram554_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram560_run box27686_5_gram560_left_eq box27686_5_gram560_right_eq box27686_5_gram561_checked box27686_5_gram576_checked

def box27686_5_gram554 : Tree 12 := .split 0 0x0 1 7 (-39866347068119) box27686_5_gram555 box27686_5_gram560
private theorem box27686_5_gram554_checked : box27686_5_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram534_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram554_run box27686_5_gram554_left_eq box27686_5_gram554_right_eq box27686_5_gram555_checked box27686_5_gram560_checked

def box27686_5_gram534 : Tree 12 := .split 0 0x0 3 7 (83995899554822) box27686_5_gram535 box27686_5_gram554
private theorem box27686_5_gram534_checked : box27686_5_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram496_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram534_run box27686_5_gram534_left_eq box27686_5_gram534_right_eq box27686_5_gram535_checked box27686_5_gram554_checked

def box27686_5_gram496 : Tree 12 := .split 0 0x0 1 10 (63442039038289) box27686_5_gram497 box27686_5_gram534
private theorem box27686_5_gram496_checked : box27686_5_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram460_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram496_run box27686_5_gram496_left_eq box27686_5_gram496_right_eq box27686_5_gram497_checked box27686_5_gram534_checked

def box27686_5_gram460 : Tree 12 := .split 0 0x0 1 7 (-63442039038289) box27686_5_gram461 box27686_5_gram496
private theorem box27686_5_gram460_checked : box27686_5_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram400_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram460_run box27686_5_gram460_left_eq box27686_5_gram460_right_eq box27686_5_gram461_checked box27686_5_gram496_checked

def box27686_5_gram400 : Tree 12 := .split 0 0x0 3 7 (59815841293924) box27686_5_gram401 box27686_5_gram460
private theorem box27686_5_gram400_checked : box27686_5_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram399_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram400_run box27686_5_gram400_left_eq box27686_5_gram400_right_eq box27686_5_gram401_checked box27686_5_gram460_checked

def box27686_5_gram599 : Tree 12 := .split 0 0x0 1 7 (-87017731008460) box27686_5_gram600 box27686_5_gram617
private theorem box27686_5_gram599_checked : box27686_5_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram598_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram599_run box27686_5_gram599_left_eq box27686_5_gram599_right_eq box27686_5_gram600_checked box27686_5_gram617_checked

def box27686_5_gram598 : Tree 12 := .split 1 0x75a1 3 7 (35635783033026) box27686_5_gram599 box27686_5_gram632
private theorem box27686_5_gram598_checked : box27686_5_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram597_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram598_run box27686_5_gram598_left_eq box27686_5_gram598_right_eq box27686_5_gram599_checked box27686_5_gram632_checked

def box27686_5_gram663 : Tree 12 := .split 3 0x54a1a471a351 3 7 (35635783033026) box27686_5_gram664 box27686_5_gram683
private theorem box27686_5_gram663_checked : box27686_5_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram597_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram663_run box27686_5_gram663_left_eq box27686_5_gram663_right_eq box27686_5_gram664_checked box27686_5_gram683_checked

def box27686_5_gram597 : Tree 12 := .split 0 0x0 1 10 (157744806918971) box27686_5_gram598 box27686_5_gram663
private theorem box27686_5_gram597_checked : box27686_5_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram596_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram597_run box27686_5_gram597_left_eq box27686_5_gram597_right_eq box27686_5_gram598_checked box27686_5_gram663_checked

def box27686_5_gram715 : Tree 12 := .split 8 0x21732130321021733210217321303270 1 7 (-39866347068119) box27686_5_gram716 box27686_5_gram739
private theorem box27686_5_gram715_checked : box27686_5_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram699_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram715_run box27686_5_gram715_left_eq box27686_5_gram715_right_eq box27686_5_gram716_checked box27686_5_gram739_checked

def box27686_5_gram699 : Tree 12 := .split 0 0x0 3 7 (35635783033026) box27686_5_gram700 box27686_5_gram715
private theorem box27686_5_gram699_checked : box27686_5_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram698_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram699_run box27686_5_gram699_left_eq box27686_5_gram699_right_eq box27686_5_gram700_checked box27686_5_gram715_checked

def box27686_5_gram698 : Tree 12 := .split 1 0x7031 1 10 (157744806918971) box27686_5_gram699 box27686_5_gram746
private theorem box27686_5_gram698_checked : box27686_5_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram596_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram698_run box27686_5_gram698_left_eq box27686_5_gram698_right_eq box27686_5_gram699_checked box27686_5_gram746_checked

def box27686_5_gram596 : Tree 12 := .split 0 0x0 1 7 (-63442039038289) box27686_5_gram597 box27686_5_gram698
private theorem box27686_5_gram596_checked : box27686_5_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram595_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram596_run box27686_5_gram596_left_eq box27686_5_gram596_right_eq box27686_5_gram597_checked box27686_5_gram698_checked

def box27686_5_gram759 : Tree 12 := .split 1 0x75a1 3 7 (83995899554822) box27686_5_gram760 box27686_5_gram789
private theorem box27686_5_gram759_checked : box27686_5_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram758_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram759_run box27686_5_gram759_left_eq box27686_5_gram759_right_eq box27686_5_gram760_checked box27686_5_gram789_checked

def box27686_5_gram758 : Tree 12 := .split 0 0x0 1 10 (157744806918971) box27686_5_gram759 box27686_5_gram802
private theorem box27686_5_gram758_checked : box27686_5_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram757_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram758_run box27686_5_gram758_left_eq box27686_5_gram758_right_eq box27686_5_gram759_checked box27686_5_gram802_checked

def box27686_5_gram817 : Tree 12 := .split 0 0x0 1 7 (-39866347068119) box27686_5_gram818 box27686_5_gram843
private theorem box27686_5_gram817_checked : box27686_5_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram816_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram817_run box27686_5_gram817_left_eq box27686_5_gram817_right_eq box27686_5_gram818_checked box27686_5_gram843_checked

def box27686_5_gram856 : Tree 12 := .split 0 0x0 1 7 (-39866347068119) box27686_5_gram857 box27686_5_gram878
private theorem box27686_5_gram856_checked : box27686_5_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram816_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram856_run box27686_5_gram856_left_eq box27686_5_gram856_right_eq box27686_5_gram857_checked box27686_5_gram878_checked

def box27686_5_gram816 : Tree 12 := .split 0 0x0 3 7 (83995899554822) box27686_5_gram817 box27686_5_gram856
private theorem box27686_5_gram816_checked : box27686_5_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram815_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram816_run box27686_5_gram816_left_eq box27686_5_gram816_right_eq box27686_5_gram817_checked box27686_5_gram856_checked

def box27686_5_gram815 : Tree 12 := .split 0 0x0 1 10 (157744806918971) box27686_5_gram816 box27686_5_gram889
private theorem box27686_5_gram815_checked : box27686_5_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram757_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram815_run box27686_5_gram815_left_eq box27686_5_gram815_right_eq box27686_5_gram816_checked box27686_5_gram889_checked

def box27686_5_gram757 : Tree 12 := .split 0 0x0 1 7 (-63442039038289) box27686_5_gram758 box27686_5_gram815
private theorem box27686_5_gram757_checked : box27686_5_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram595_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram757_run box27686_5_gram757_left_eq box27686_5_gram757_right_eq box27686_5_gram758_checked box27686_5_gram815_checked

def box27686_5_gram595 : Tree 12 := .split 1 0x61a5 3 7 (59815841293924) box27686_5_gram596 box27686_5_gram757
private theorem box27686_5_gram595_checked : box27686_5_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram399_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram595_run box27686_5_gram595_left_eq box27686_5_gram595_right_eq box27686_5_gram596_checked box27686_5_gram757_checked

def box27686_5_gram399 : Tree 12 := .split 0 0x0 1 10 (110593422978630) box27686_5_gram400 box27686_5_gram595
private theorem box27686_5_gram399_checked : box27686_5_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram305_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram399_run box27686_5_gram399_left_eq box27686_5_gram399_right_eq box27686_5_gram400_checked box27686_5_gram595_checked

def box27686_5_gram305 : Tree 12 := .split 0 0x0 1 7 (-110593422978630) box27686_5_gram306 box27686_5_gram399
private theorem box27686_5_gram305_checked : box27686_5_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram304_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram305_run box27686_5_gram305_left_eq box27686_5_gram305_right_eq box27686_5_gram306_checked box27686_5_gram399_checked

def box27686_5_gram919 : Tree 12 := .split 0 0x0 1 10 (87017731008459) box27686_5_gram920 box27686_5_gram935
private theorem box27686_5_gram919_checked : box27686_5_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram918_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram919_run box27686_5_gram919_left_eq box27686_5_gram919_right_eq box27686_5_gram920_checked box27686_5_gram935_checked

def box27686_5_gram918 : Tree 12 := .split 1 0x8471 3 7 (132356016076618) box27686_5_gram919 box27686_5_gram946
private theorem box27686_5_gram918_checked : box27686_5_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram912_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram918_run box27686_5_gram918_left_eq box27686_5_gram918_right_eq box27686_5_gram919_checked box27686_5_gram946_checked

def box27686_5_gram912 : Tree 12 := .split 1 0xa381 1 7 (-52807798819821) box27686_5_gram913 box27686_5_gram918
private theorem box27686_5_gram912_checked : box27686_5_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram902_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram912_run box27686_5_gram912_left_eq box27686_5_gram912_right_eq box27686_5_gram913_checked box27686_5_gram918_checked

def box27686_5_gram902 : Tree 12 := .split 0 0x0 1 10 (63442039038289) box27686_5_gram903 box27686_5_gram912
private theorem box27686_5_gram902_checked : box27686_5_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram901_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram902_run box27686_5_gram902_left_eq box27686_5_gram902_right_eq box27686_5_gram903_checked box27686_5_gram912_checked

def box27686_5_gram901 : Tree 12 := .split 0 0x0 3 7 (156536074337516) box27686_5_gram902 box27686_5_gram951
private theorem box27686_5_gram901_checked : box27686_5_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram899_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram901_run box27686_5_gram901_left_eq box27686_5_gram901_right_eq box27686_5_gram902_checked box27686_5_gram951_checked

def box27686_5_gram899 : Tree 12 := .split 0 0x0 1 7 (-89324942541693) box27686_5_gram900 box27686_5_gram901
private theorem box27686_5_gram899_checked : box27686_5_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram898_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram899_run box27686_5_gram899_left_eq box27686_5_gram899_right_eq box27686_5_gram900_checked box27686_5_gram901_checked

def box27686_5_gram898 : Tree 12 := .split 0 0x0 1 10 (110593422978630) box27686_5_gram899 box27686_5_gram952
private theorem box27686_5_gram898_checked : box27686_5_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram304_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram898_run box27686_5_gram898_left_eq box27686_5_gram898_right_eq box27686_5_gram899_checked box27686_5_gram952_checked

def box27686_5_gram304 : Tree 12 := .split 0 0x0 3 7 (108175957815720) box27686_5_gram305 box27686_5_gram898
private theorem box27686_5_gram304_checked : box27686_5_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram304_run box27686_5_gram304_left_eq box27686_5_gram304_right_eq box27686_5_gram305_checked box27686_5_gram898_checked

def box27686_5_gram0 : Tree 12 := .split 6 0x321021303210647243909140 3 7 (11455724772129) box27686_5_gram1 box27686_5_gram304
private theorem box27686_5_gram0_checked : box27686_5_gram0.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_start = true :=
  Tree.checkToFrom_split_eq box27686_5_gram0_run box27686_5_gram0_left_eq box27686_5_gram0_right_eq box27686_5_gram1_checked box27686_5_gram304_checked

def box27686_5 : CoherenceTree 12 := .box box27686_5_gram0

theorem box27686_5_checked : box27686_5.withAngles row27686Pattern row27686Orientation.signs row27686Cuts
    (fun _ _ => false) (204711472905845, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27686Pattern) (s := row27686Orientation.signs) (cuts := row27686Cuts)
    (finish := (fun _ _ => false)) (b := (204711472905845, 204896190859312)) (t := box27686_5_gram0)
    box27686_5_start_eq box27686_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
