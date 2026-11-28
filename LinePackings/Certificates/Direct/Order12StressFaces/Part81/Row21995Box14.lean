module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram178
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram196
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram211
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram227
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram247
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram262
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram280
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram295
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram311
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram318
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram331
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram346
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram362
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram373
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram386
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram391
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram403
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram418
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram434
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram439
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram453
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram468
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram483
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram505
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram516
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram525
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.box21995_14_gram544

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_14_gram13 : Tree 12 := .split 7 0x2130b7203210b251b05180512150 1 11 (61216553046242) box21995_14_gram14 box21995_14_gram25
private theorem box21995_14_gram13_checked : box21995_14_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram13_run box21995_14_gram13_left_eq box21995_14_gram13_right_eq box21995_14_gram14_checked box21995_14_gram25_checked

def box21995_14_gram12 : Tree 12 := .split 0 0x0 0 5 (187845852848703) box21995_14_gram13 box21995_14_gram42
private theorem box21995_14_gram12_checked : box21995_14_gram12.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram12_run box21995_14_gram12_left_eq box21995_14_gram12_right_eq box21995_14_gram13_checked box21995_14_gram42_checked

def box21995_14_gram4 : Tree 12 := .split 0 0x0 1 11 (50403822783731) box21995_14_gram5 box21995_14_gram12
private theorem box21995_14_gram4_checked : box21995_14_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram4_run box21995_14_gram4_left_eq box21995_14_gram4_right_eq box21995_14_gram5_checked box21995_14_gram12_checked

def box21995_14_gram2 : Tree 12 := .split 0 0x0 0 5 (166362283954900) box21995_14_gram3 box21995_14_gram4
private theorem box21995_14_gram2_checked : box21995_14_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram2_run box21995_14_gram2_left_eq box21995_14_gram2_right_eq box21995_14_gram3_checked box21995_14_gram4_checked

def box21995_14_gram66 : Tree 12 := .split 0 0x0 0 5 (177104068401801) box21995_14_gram67 box21995_14_gram78
private theorem box21995_14_gram66_checked : box21995_14_gram66.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram66_run box21995_14_gram66_left_eq box21995_14_gram66_right_eq box21995_14_gram67_checked box21995_14_gram78_checked

def box21995_14_gram103 : Tree 12 := .split 2 0xb720b251 1 11 (88248378702519) box21995_14_gram104 box21995_14_gram117
private theorem box21995_14_gram103_checked : box21995_14_gram103.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram91_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram103_run box21995_14_gram103_left_eq box21995_14_gram103_right_eq box21995_14_gram104_checked box21995_14_gram117_checked

def box21995_14_gram91 : Tree 12 := .split 0 0x0 0 5 (177104068401801) box21995_14_gram92 box21995_14_gram103
private theorem box21995_14_gram91_checked : box21995_14_gram91.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram65_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram91_run box21995_14_gram91_left_eq box21995_14_gram91_right_eq box21995_14_gram92_checked box21995_14_gram103_checked

def box21995_14_gram65 : Tree 12 := .split 6 0xb720b25121303210b0512150 1 11 (82842013571264) box21995_14_gram66 box21995_14_gram91
private theorem box21995_14_gram65_checked : box21995_14_gram65.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram64_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram65_run box21995_14_gram65_left_eq box21995_14_gram65_right_eq box21995_14_gram66_checked box21995_14_gram91_checked

def box21995_14_gram148 : Tree 12 := .split 0 0x0 0 5 (198587637295604) box21995_14_gram149 box21995_14_gram166
private theorem box21995_14_gram148_checked : box21995_14_gram148.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram132_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram148_run box21995_14_gram148_left_eq box21995_14_gram148_right_eq box21995_14_gram149_checked box21995_14_gram166_checked

def box21995_14_gram132 : Tree 12 := .split 0 0x0 1 11 (82842013571264) box21995_14_gram133 box21995_14_gram148
private theorem box21995_14_gram132_checked : box21995_14_gram132.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram64_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram132_run box21995_14_gram132_left_eq box21995_14_gram132_right_eq box21995_14_gram133_checked box21995_14_gram148_checked

def box21995_14_gram64 : Tree 12 := .split 0 0x0 0 5 (187845852848703) box21995_14_gram65 box21995_14_gram132
private theorem box21995_14_gram64_checked : box21995_14_gram64.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram64_run box21995_14_gram64_left_eq box21995_14_gram64_right_eq box21995_14_gram65_checked box21995_14_gram132_checked

def box21995_14_gram195 : Tree 12 := .split 0 0x0 1 11 (99061108965030) box21995_14_gram196 box21995_14_gram211
private theorem box21995_14_gram195_checked : box21995_14_gram195.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram177_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram195_run box21995_14_gram195_left_eq box21995_14_gram195_right_eq box21995_14_gram196_checked box21995_14_gram211_checked

def box21995_14_gram177 : Tree 12 := .split 0 0x0 0 5 (177104068401801) box21995_14_gram178 box21995_14_gram195
private theorem box21995_14_gram177_checked : box21995_14_gram177.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram176_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram177_run box21995_14_gram177_left_eq box21995_14_gram177_right_eq box21995_14_gram178_checked box21995_14_gram195_checked

def box21995_14_gram246 : Tree 12 := .split 0 0x0 1 11 (109873839227541) box21995_14_gram247 box21995_14_gram262
private theorem box21995_14_gram246_checked : box21995_14_gram246.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram226_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram246_run box21995_14_gram246_left_eq box21995_14_gram246_right_eq box21995_14_gram247_checked box21995_14_gram262_checked

def box21995_14_gram226 : Tree 12 := .split 0 0x0 0 5 (177104068401801) box21995_14_gram227 box21995_14_gram246
private theorem box21995_14_gram226_checked : box21995_14_gram226.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram176_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram226_run box21995_14_gram226_left_eq box21995_14_gram226_right_eq box21995_14_gram227_checked box21995_14_gram246_checked

def box21995_14_gram176 : Tree 12 := .split 0 0x0 1 11 (104467474096286) box21995_14_gram177 box21995_14_gram226
private theorem box21995_14_gram176_checked : box21995_14_gram176.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram175_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram176_run box21995_14_gram176_left_eq box21995_14_gram176_right_eq box21995_14_gram177_checked box21995_14_gram226_checked

def box21995_14_gram279 : Tree 12 := .split 1 0x8051 1 11 (99061108965030) box21995_14_gram280 box21995_14_gram295
private theorem box21995_14_gram279_checked : box21995_14_gram279.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram278_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram279_run box21995_14_gram279_left_eq box21995_14_gram279_right_eq box21995_14_gram280_checked box21995_14_gram295_checked

def box21995_14_gram310 : Tree 12 := .split 1 0x5310 1 11 (99061108965030) box21995_14_gram311 box21995_14_gram318
private theorem box21995_14_gram310_checked : box21995_14_gram310.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram278_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram310_run box21995_14_gram310_left_eq box21995_14_gram310_right_eq box21995_14_gram311_checked box21995_14_gram318_checked

def box21995_14_gram278 : Tree 12 := .split 0 0x0 0 5 (198587637295604) box21995_14_gram279 box21995_14_gram310
private theorem box21995_14_gram278_checked : box21995_14_gram278.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram277_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram278_run box21995_14_gram278_left_eq box21995_14_gram278_right_eq box21995_14_gram279_checked box21995_14_gram310_checked

def box21995_14_gram330 : Tree 12 := .split 1 0x8051 1 11 (109873839227541) box21995_14_gram331 box21995_14_gram346
private theorem box21995_14_gram330_checked : box21995_14_gram330.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram329_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram330_run box21995_14_gram330_left_eq box21995_14_gram330_right_eq box21995_14_gram331_checked box21995_14_gram346_checked

def box21995_14_gram361 : Tree 12 := .split 7 0x8021738582532153325021505310 1 11 (109873839227541) box21995_14_gram362 box21995_14_gram373
private theorem box21995_14_gram361_checked : box21995_14_gram361.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram329_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram361_run box21995_14_gram361_left_eq box21995_14_gram361_right_eq box21995_14_gram362_checked box21995_14_gram373_checked

def box21995_14_gram329 : Tree 12 := .split 0 0x0 0 5 (198587637295604) box21995_14_gram330 box21995_14_gram361
private theorem box21995_14_gram329_checked : box21995_14_gram329.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram277_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram329_run box21995_14_gram329_left_eq box21995_14_gram329_right_eq box21995_14_gram330_checked box21995_14_gram361_checked

def box21995_14_gram277 : Tree 12 := .split 0 0x0 1 11 (104467474096286) box21995_14_gram278 box21995_14_gram329
private theorem box21995_14_gram277_checked : box21995_14_gram277.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram175_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram277_run box21995_14_gram277_left_eq box21995_14_gram277_right_eq box21995_14_gram278_checked box21995_14_gram329_checked

def box21995_14_gram175 : Tree 12 := .split 0 0x0 0 5 (187845852848703) box21995_14_gram176 box21995_14_gram277
private theorem box21995_14_gram175_checked : box21995_14_gram175.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram175_run box21995_14_gram175_left_eq box21995_14_gram175_right_eq box21995_14_gram176_checked box21995_14_gram277_checked

def box21995_14_gram63 : Tree 12 := .split 0 0x0 1 11 (93654743833775) box21995_14_gram64 box21995_14_gram175
private theorem box21995_14_gram63_checked : box21995_14_gram63.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram63_run box21995_14_gram63_left_eq box21995_14_gram63_right_eq box21995_14_gram64_checked box21995_14_gram175_checked

def box21995_14_gram61 : Tree 12 := .split 0 0x0 0 5 (166362283954900) box21995_14_gram62 box21995_14_gram63
private theorem box21995_14_gram61_checked : box21995_14_gram61.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram61_run box21995_14_gram61_left_eq box21995_14_gram61_right_eq box21995_14_gram62_checked box21995_14_gram63_checked

def box21995_14_gram1 : Tree 12 := .split 10 0x5021213032102153213032102153213032102153 1 11 (72029283308753) box21995_14_gram2 box21995_14_gram61
private theorem box21995_14_gram1_checked : box21995_14_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram1_run box21995_14_gram1_left_eq box21995_14_gram1_right_eq box21995_14_gram2_checked box21995_14_gram61_checked

def box21995_14_gram402 : Tree 12 := .split 0 0x0 1 11 (120686569490052) box21995_14_gram403 box21995_14_gram418
private theorem box21995_14_gram402_checked : box21995_14_gram402.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram390_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram402_run box21995_14_gram402_left_eq box21995_14_gram402_right_eq box21995_14_gram403_checked box21995_14_gram418_checked

def box21995_14_gram390 : Tree 12 := .split 0 0x0 0 5 (177104068401801) box21995_14_gram391 box21995_14_gram402
private theorem box21995_14_gram390_checked : box21995_14_gram390.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram389_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram390_run box21995_14_gram390_left_eq box21995_14_gram390_right_eq box21995_14_gram391_checked box21995_14_gram402_checked

def box21995_14_gram433 : Tree 12 := .split 0 0x0 0 5 (177104068401801) box21995_14_gram434 box21995_14_gram439
private theorem box21995_14_gram433_checked : box21995_14_gram433.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram389_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram433_run box21995_14_gram433_left_eq box21995_14_gram433_right_eq box21995_14_gram434_checked box21995_14_gram439_checked

def box21995_14_gram389 : Tree 12 := .split 1 0x8051 1 11 (126092934621308) box21995_14_gram390 box21995_14_gram433
private theorem box21995_14_gram389_checked : box21995_14_gram389.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram388_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram389_run box21995_14_gram389_left_eq box21995_14_gram389_right_eq box21995_14_gram390_checked box21995_14_gram433_checked

def box21995_14_gram452 : Tree 12 := .split 0 0x0 1 11 (120686569490052) box21995_14_gram453 box21995_14_gram468
private theorem box21995_14_gram452_checked : box21995_14_gram452.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram451_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram452_run box21995_14_gram452_left_eq box21995_14_gram452_right_eq box21995_14_gram453_checked box21995_14_gram468_checked

def box21995_14_gram451 : Tree 12 := .split 3 0x809191b0b051 0 5 (198587637295604) box21995_14_gram452 box21995_14_gram483
private theorem box21995_14_gram451_checked : box21995_14_gram451.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram450_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram451_run box21995_14_gram451_left_eq box21995_14_gram451_right_eq box21995_14_gram452_checked box21995_14_gram483_checked

def box21995_14_gram504 : Tree 12 := .split 3 0x80b998b1b051 0 5 (198587637295604) box21995_14_gram505 box21995_14_gram516
private theorem box21995_14_gram504_checked : box21995_14_gram504.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram450_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram504_run box21995_14_gram504_left_eq box21995_14_gram504_right_eq box21995_14_gram505_checked box21995_14_gram516_checked

def box21995_14_gram450 : Tree 12 := .split 0 0x0 1 11 (126092934621308) box21995_14_gram451 box21995_14_gram504
private theorem box21995_14_gram450_checked : box21995_14_gram450.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram388_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram450_run box21995_14_gram450_left_eq box21995_14_gram450_right_eq box21995_14_gram451_checked box21995_14_gram504_checked

def box21995_14_gram388 : Tree 12 := .split 0 0x0 0 5 (187845852848703) box21995_14_gram389 box21995_14_gram450
private theorem box21995_14_gram388_checked : box21995_14_gram388.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram387_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram388_run box21995_14_gram388_left_eq box21995_14_gram388_right_eq box21995_14_gram389_checked box21995_14_gram450_checked

def box21995_14_gram387 : Tree 12 := .split 0 0x0 1 11 (136905664883819) box21995_14_gram388 box21995_14_gram525
private theorem box21995_14_gram387_checked : box21995_14_gram387.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram385_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram387_run box21995_14_gram387_left_eq box21995_14_gram387_right_eq box21995_14_gram388_checked box21995_14_gram525_checked

def box21995_14_gram385 : Tree 12 := .split 0 0x0 0 5 (166362283954900) box21995_14_gram386 box21995_14_gram387
private theorem box21995_14_gram385_checked : box21995_14_gram385.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram384_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram385_run box21995_14_gram385_left_eq box21995_14_gram385_right_eq box21995_14_gram386_checked box21995_14_gram387_checked

def box21995_14_gram384 : Tree 12 := .split 10 0x5021213032102153213032102153213032102153 1 11 (158531125408841) box21995_14_gram385 box21995_14_gram544
private theorem box21995_14_gram384_checked : box21995_14_gram384.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram384_run box21995_14_gram384_left_eq box21995_14_gram384_right_eq box21995_14_gram385_checked box21995_14_gram544_checked

def box21995_14_gram0 : Tree 12 := .split 7 0x8051502121303210215321303210 1 11 (115280204358797) box21995_14_gram1 box21995_14_gram384
private theorem box21995_14_gram0_checked : box21995_14_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_start = true :=
  Tree.checkToFrom_split_eq box21995_14_gram0_run box21995_14_gram0_left_eq box21995_14_gram0_right_eq box21995_14_gram1_checked box21995_14_gram384_checked

def box21995_14 : CoherenceTree 12 := .box box21995_14_gram0

theorem box21995_14_checked : box21995_14.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21995_14_gram0)
    box21995_14_start_eq box21995_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
