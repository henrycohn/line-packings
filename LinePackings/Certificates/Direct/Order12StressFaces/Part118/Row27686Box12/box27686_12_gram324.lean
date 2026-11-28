module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram300_right.bind (run row27686Orientation.signs 18 0x217332105031923021302173a953954354715371954184314031327075a1547143717031))).map Grid.toRows)
private def box27686_12_gram324_run0 : Option (Grid 12) := box27686_12_gram324_run0Rows.map Grid.ofRows
private theorem box27686_12_gram324_run0_eq : (box27686_12_gram300_right.bind (run row27686Orientation.signs 18 0x217332105031923021302173a953954354715371954184314031327075a1547143717031)) = box27686_12_gram324_run0 := by decide +kernel

private theorem box27686_12_gram324_run : box27686_12_gram300_right.bind (run row27686Orientation.signs 18 0x217332105031923021302173a953954354715371954184314031327075a1547143717031) = box27686_12_gram324_run0 :=
  box27686_12_gram324_run0_eq

private def box27686_12_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram324_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram324_left : Option (Grid 12) := box27686_12_gram324_leftRows.map Grid.ofRows
private theorem box27686_12_gram324_left_eq : splitChild? row27686Orientation.signs box27686_12_gram324_run0 0 0 1 10 (136392300865726) false = box27686_12_gram324_left := by decide +kernel

private def box27686_12_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram324_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram324_right : Option (Grid 12) := box27686_12_gram324_rightRows.map Grid.ofRows
private theorem box27686_12_gram324_right_eq : splitChild? row27686Orientation.signs box27686_12_gram324_run0 0 0 1 10 (136392300865726) true = box27686_12_gram324_right := by decide +kernel

private def box27686_12_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram324_left.bind (run row27686Orientation.signs 8 0x537150413210217375a1a47121303210))).map Grid.toRows)
private def box27686_12_gram325_run0 : Option (Grid 12) := box27686_12_gram325_run0Rows.map Grid.ofRows
private theorem box27686_12_gram325_run0_eq : (box27686_12_gram324_left.bind (run row27686Orientation.signs 8 0x537150413210217375a1a47121303210)) = box27686_12_gram325_run0 := by decide +kernel

private theorem box27686_12_gram325_run : box27686_12_gram324_left.bind (run row27686Orientation.signs 8 0x537150413210217375a1a47121303210) = box27686_12_gram325_run0 :=
  box27686_12_gram325_run0_eq

private def box27686_12_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram325_run0 0 0 3 7 (-21694348053361) false).map Grid.toRows)
private def box27686_12_gram325_left : Option (Grid 12) := box27686_12_gram325_leftRows.map Grid.ofRows
private theorem box27686_12_gram325_left_eq : splitChild? row27686Orientation.signs box27686_12_gram325_run0 0 0 3 7 (-21694348053361) false = box27686_12_gram325_left := by decide +kernel

private def box27686_12_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram325_run0 0 0 3 7 (-21694348053361) true).map Grid.toRows)
private def box27686_12_gram325_right : Option (Grid 12) := box27686_12_gram325_rightRows.map Grid.ofRows
private theorem box27686_12_gram325_right_eq : splitChild? row27686Orientation.signs box27686_12_gram325_run0 0 0 3 7 (-21694348053361) true = box27686_12_gram325_right := by decide +kernel

private def box27686_12_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram325_left.bind (run row27686Orientation.signs 31 0x52732173213032102173213032102173213032102173a9409140213063203210217360525371503140312130321087a375a352732173a0739143a3714371))).map Grid.toRows)
private def box27686_12_gram326_run0 : Option (Grid 12) := box27686_12_gram326_run0Rows.map Grid.ofRows
private theorem box27686_12_gram326_run0_eq : (box27686_12_gram325_left.bind (run row27686Orientation.signs 31 0x52732173213032102173213032102173213032102173a9409140213063203210217360525371503140312130321087a375a352732173a0739143a3714371)) = box27686_12_gram326_run0 := by decide +kernel

private theorem box27686_12_gram326_run : box27686_12_gram325_left.bind (run row27686Orientation.signs 31 0x52732173213032102173213032102173213032102173a9409140213063203210217360525371503140312130321087a375a352732173a0739143a3714371) = box27686_12_gram326_run0 :=
  box27686_12_gram326_run0_eq

private def box27686_12_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram326_run0 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram326_left : Option (Grid 12) := box27686_12_gram326_leftRows.map Grid.ofRows
private theorem box27686_12_gram326_left_eq : splitChild? row27686Orientation.signs box27686_12_gram326_run0 0 0 1 7 (-78228204475853) false = box27686_12_gram326_left := by decide +kernel

private def box27686_12_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram326_run0 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram326_right : Option (Grid 12) := box27686_12_gram326_rightRows.map Grid.ofRows
private theorem box27686_12_gram326_right_eq : splitChild? row27686Orientation.signs box27686_12_gram326_run0 0 0 1 7 (-78228204475853) true = box27686_12_gram326_right := by decide +kernel

private def box27686_12_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram326_left.bind (run row27686Orientation.signs 32 0x9672976296a176919671a961a6517651a6906190961096b861a59873927391737692605297315031a6218621a940974091402130321086b982a761a592a38793a9839873a273827352732173904396727632a97198715371a041973170314031a6219740914021309210321061a587a375a392a3a983a973a27321739853a653954391439043635275a18571a4715471a37153714371974173419731703121303210))).map Grid.toRows)
private def box27686_12_gram327_run0 : Option (Grid 12) := box27686_12_gram327_run0Rows.map Grid.ofRows
private theorem box27686_12_gram327_run0_eq : (box27686_12_gram326_left.bind (run row27686Orientation.signs 32 0x9672976296a176919671a961a6517651a6906190961096b861a59873927391737692605297315031a6218621a940974091402130321086b982a761a592a38793a9839873a273827352732173904396727632a97198715371a041973170314031a6219740914021309210321061a587a375a392a3a983a973a27321739853a653954391439043635275a18571a4715471a37153714371974173419731703121303210)) = box27686_12_gram327_run0 := by decide +kernel

private def box27686_12_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram327_run0.bind (run row27686Orientation.signs 32 0x9672976296a176919671a961a6517651a6906190961096b861a59873927391737692605297315031a6218621a940974091402130321086b982a761a592a38793a9839873a273827352732173904396727632a97198715371a041973170314031a621))).map Grid.toRows)
private def box27686_12_gram327_run32 : Option (Grid 12) := box27686_12_gram327_run32Rows.map Grid.ofRows
private theorem box27686_12_gram327_run32_eq : (box27686_12_gram327_run0.bind (run row27686Orientation.signs 32 0x9672976296a176919671a961a6517651a6906190961096b861a59873927391737692605297315031a6218621a940974091402130321086b982a761a592a38793a9839873a273827352732173904396727632a97198715371a041973170314031a621)) = box27686_12_gram327_run32 := by decide +kernel

private def box27686_12_gram327_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram327_run32.bind (run row27686Orientation.signs 17 0x9672976296a176919671a961a6517651a6906190961096b861a59873927391737692))).map Grid.toRows)
private def box27686_12_gram327_run64 : Option (Grid 12) := box27686_12_gram327_run64Rows.map Grid.ofRows
private theorem box27686_12_gram327_run64_eq : (box27686_12_gram327_run32.bind (run row27686Orientation.signs 17 0x9672976296a176919671a961a6517651a6906190961096b861a59873927391737692)) = box27686_12_gram327_run64 := by decide +kernel

private theorem box27686_12_gram327_run : box27686_12_gram326_left.bind (run row27686Orientation.signs 81 0x9672976296a176919671a961a6517651a6906190961096b861a59873927391737692605297315031a6218621a940974091402130321086b982a761a592a38793a9839873a273827352732173904396727632a97198715371a041973170314031a6219740914021309210321061a587a375a392a3a983a973a27321739853a653954391439043635275a18571a4715471a37153714371974173419731703121303210) = box27686_12_gram327_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x9672976296a176919671a961a6517651a6906190961096b861a59873927391737692605297315031a6218621a940974091402130321086b982a761a592a38793a9839873a273827352732173904396727632a97198715371a041973170314031a6219740914021309210321061a587a375a392a3a983a973a27321739853a653954391439043635275a18571a4715471a37153714371974173419731703121303210 box27686_12_gram327_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x9672976296a176919671a961a6517651a6906190961096b861a59873927391737692605297315031a6218621a940974091402130321086b982a761a592a38793a9839873a273827352732173904396727632a97198715371a041973170314031a621 box27686_12_gram327_run32_eq (box27686_12_gram327_run64_eq))

def box27686_12_gram327 : Tree 12 := .close 81 0x9672976296a176919671a961a6517651a6906190961096b861a59873927391737692605297315031a6218621a940974091402130321086b982a761a592a38793a9839873a273827352732173904396727632a97198715371a041973170314031a6219740914021309210321061a587a375a392a3a983a973a27321739853a653954391439043635275a18571a4715471a37153714371974173419731703121303210
private theorem box27686_12_gram327_checked : box27686_12_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram326_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram327_run (by decide +kernel)

private def box27686_12_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram326_right.bind (run row27686Orientation.signs 32 0x9265967395735273975363729562635276329671973192317621632197409140213092103210917475a35273917321737692967261527632703253714031974021309210321052732173914390436352703275a1a3715371437197417031))).map Grid.toRows)
private def box27686_12_gram328_run0 : Option (Grid 12) := box27686_12_gram328_run0Rows.map Grid.ofRows
private theorem box27686_12_gram328_run0_eq : (box27686_12_gram326_right.bind (run row27686Orientation.signs 32 0x9265967395735273975363729562635276329671973192317621632197409140213092103210917475a35273917321737692967261527632703253714031974021309210321052732173914390436352703275a1a3715371437197417031)) = box27686_12_gram328_run0 := by decide +kernel

private def box27686_12_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram328_run0.bind (run row27686Orientation.signs 15 0x926596739573527397536372956263527632967197319231762163219740))).map Grid.toRows)
private def box27686_12_gram328_run32 : Option (Grid 12) := box27686_12_gram328_run32Rows.map Grid.ofRows
private theorem box27686_12_gram328_run32_eq : (box27686_12_gram328_run0.bind (run row27686Orientation.signs 15 0x926596739573527397536372956263527632967197319231762163219740)) = box27686_12_gram328_run32 := by decide +kernel

private theorem box27686_12_gram328_run : box27686_12_gram326_right.bind (run row27686Orientation.signs 47 0x9265967395735273975363729562635276329671973192317621632197409140213092103210917475a35273917321737692967261527632703253714031974021309210321052732173914390436352703275a1a3715371437197417031) = box27686_12_gram328_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x9265967395735273975363729562635276329671973192317621632197409140213092103210917475a35273917321737692967261527632703253714031974021309210321052732173914390436352703275a1a3715371437197417031 box27686_12_gram328_run0_eq (box27686_12_gram328_run32_eq)

def box27686_12_gram328 : Tree 12 := .close 47 0x9265967395735273975363729562635276329671973192317621632197409140213092103210917475a35273917321737692967261527632703253714031974021309210321052732173914390436352703275a1a3715371437197417031
private theorem box27686_12_gram328_checked : box27686_12_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram326_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram328_run (by decide +kernel)

def box27686_12_gram326 : Tree 12 := .split 31 0x52732173213032102173213032102173213032102173a9409140213063203210217360525371503140312130321087a375a352732173a0739143a3714371 1 7 (-78228204475853) box27686_12_gram327 box27686_12_gram328
private theorem box27686_12_gram326_checked : box27686_12_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram325_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram326_run box27686_12_gram326_left_eq box27686_12_gram326_right_eq box27686_12_gram327_checked box27686_12_gram328_checked

private def box27686_12_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram325_right.bind (run row27686Orientation.signs 13 0x5273217321303210217321306320321060522130321052732173))).map Grid.toRows)
private def box27686_12_gram329_run0 : Option (Grid 12) := box27686_12_gram329_run0Rows.map Grid.ofRows
private theorem box27686_12_gram329_run0_eq : (box27686_12_gram325_right.bind (run row27686Orientation.signs 13 0x5273217321303210217321306320321060522130321052732173)) = box27686_12_gram329_run0 := by decide +kernel

private theorem box27686_12_gram329_run : box27686_12_gram325_right.bind (run row27686Orientation.signs 13 0x5273217321303210217321306320321060522130321052732173) = box27686_12_gram329_run0 :=
  box27686_12_gram329_run0_eq

private def box27686_12_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram329_run0 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram329_left : Option (Grid 12) := box27686_12_gram329_leftRows.map Grid.ofRows
private theorem box27686_12_gram329_left_eq : splitChild? row27686Orientation.signs box27686_12_gram329_run0 0 0 1 7 (-78228204475853) false = box27686_12_gram329_left := by decide +kernel

private def box27686_12_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram329_run0 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram329_right : Option (Grid 12) := box27686_12_gram329_rightRows.map Grid.ofRows
private theorem box27686_12_gram329_right_eq : splitChild? row27686Orientation.signs box27686_12_gram329_run0 0 0 1 7 (-78228204475853) true = box27686_12_gram329_right := by decide +kernel

private def box27686_12_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram329_left.bind (run row27686Orientation.signs 32 0x862182738741974061a58493a653635260529741a940984091408493a273527321738073809184715371983184314031321087a375a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_12_gram330_run0 : Option (Grid 12) := box27686_12_gram330_run0Rows.map Grid.ofRows
private theorem box27686_12_gram330_run0_eq : (box27686_12_gram329_left.bind (run row27686Orientation.signs 32 0x862182738741974061a58493a653635260529741a940984091408493a273527321738073809184715371983184314031321087a375a3a073914375a1a471a37143717031)) = box27686_12_gram330_run0 := by decide +kernel

private def box27686_12_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram330_run0.bind (run row27686Orientation.signs 2 0x86218273))).map Grid.toRows)
private def box27686_12_gram330_run32 : Option (Grid 12) := box27686_12_gram330_run32Rows.map Grid.ofRows
private theorem box27686_12_gram330_run32_eq : (box27686_12_gram330_run0.bind (run row27686Orientation.signs 2 0x86218273)) = box27686_12_gram330_run32 := by decide +kernel

private theorem box27686_12_gram330_run : box27686_12_gram329_left.bind (run row27686Orientation.signs 34 0x862182738741974061a58493a653635260529741a940984091408493a273527321738073809184715371983184314031321087a375a3a073914375a1a471a37143717031) = box27686_12_gram330_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x862182738741974061a58493a653635260529741a940984091408493a273527321738073809184715371983184314031321087a375a3a073914375a1a471a37143717031 box27686_12_gram330_run0_eq (box27686_12_gram330_run32_eq)

private def box27686_12_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram330_run32 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram330_left : Option (Grid 12) := box27686_12_gram330_leftRows.map Grid.ofRows
private theorem box27686_12_gram330_left_eq : splitChild? row27686Orientation.signs box27686_12_gram330_run32 0 0 1 10 (124759481587751) false = box27686_12_gram330_left := by decide +kernel

private def box27686_12_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram330_run32 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram330_right : Option (Grid 12) := box27686_12_gram330_rightRows.map Grid.ofRows
private theorem box27686_12_gram330_right_eq : splitChild? row27686Orientation.signs box27686_12_gram330_run32 0 0 1 10 (124759481587751) true = box27686_12_gram330_right := by decide +kernel

private def box27686_12_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram330_left.bind (run row27686Orientation.signs 32 0xa9659574a6939783a6539562635254715371a940961063b996b8b39861a5a094917498a397a387a392a390a3a9839873a273527387a175a1a471a371a041a621))).map Grid.toRows)
private def box27686_12_gram331_run0 : Option (Grid 12) := box27686_12_gram331_run0Rows.map Grid.ofRows
private theorem box27686_12_gram331_run0_eq : (box27686_12_gram330_left.bind (run row27686Orientation.signs 32 0xa9659574a6939783a6539562635254715371a940961063b996b8b39861a5a094917498a397a387a392a390a3a9839873a273527387a175a1a471a371a041a621)) = box27686_12_gram331_run0 := by decide +kernel

private theorem box27686_12_gram331_run : box27686_12_gram330_left.bind (run row27686Orientation.signs 32 0xa9659574a6939783a6539562635254715371a940961063b996b8b39861a5a094917498a397a387a392a390a3a9839873a273527387a175a1a471a371a041a621) = box27686_12_gram331_run0 :=
  box27686_12_gram331_run0_eq

def box27686_12_gram331 : Tree 12 := .close 32 0xa9659574a6939783a6539562635254715371a940961063b996b8b39861a5a094917498a397a387a392a390a3a9839873a273527387a175a1a471a371a041a621
private theorem box27686_12_gram331_checked : box27686_12_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram330_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram331_run (by decide +kernel)

private def box27686_12_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram330_right.bind (run row27686Orientation.signs 29 0xa965a69395629671a62163b996b8b39861a592a3987376926352a6218621a940961061a597a387a392a3a9839573a273527375a1a471a371a041))).map Grid.toRows)
private def box27686_12_gram332_run0 : Option (Grid 12) := box27686_12_gram332_run0Rows.map Grid.ofRows
private theorem box27686_12_gram332_run0_eq : (box27686_12_gram330_right.bind (run row27686Orientation.signs 29 0xa965a69395629671a62163b996b8b39861a592a3987376926352a6218621a940961061a597a387a392a3a9839573a273527375a1a471a371a041)) = box27686_12_gram332_run0 := by decide +kernel

private theorem box27686_12_gram332_run : box27686_12_gram330_right.bind (run row27686Orientation.signs 29 0xa965a69395629671a62163b996b8b39861a592a3987376926352a6218621a940961061a597a387a392a3a9839573a273527375a1a471a371a041) = box27686_12_gram332_run0 :=
  box27686_12_gram332_run0_eq

def box27686_12_gram332 : Tree 12 := .close 29 0xa965a69395629671a62163b996b8b39861a592a3987376926352a6218621a940961061a597a387a392a3a9839573a273527375a1a471a371a041
private theorem box27686_12_gram332_checked : box27686_12_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram330_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram332_run (by decide +kernel)

def box27686_12_gram330 : Tree 12 := .split 34 0x862182738741974061a58493a653635260529741a940984091408493a273527321738073809184715371983184314031321087a375a3a073914375a1a471a37143717031 1 10 (124759481587751) box27686_12_gram331 box27686_12_gram332
private theorem box27686_12_gram330_checked : box27686_12_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram329_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram330_run box27686_12_gram330_left_eq box27686_12_gram330_right_eq box27686_12_gram331_checked box27686_12_gram332_checked

private def box27686_12_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram329_right.bind (run row27686Orientation.signs 32 0x61a996b898b686a561a5a67575a3a693a9838573a3828732763282616321a940984021309610321086b998b661a58493a27382732173a0736072703296718041a62186217621602198402130321061a58493a27382732173807376a276327032809197419731a6216321984091402130321061a58493a273217380737032809184715371983184314031a6212130321061a587a375a3a2732173a6539143635287a175a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_12_gram333_run0 : Option (Grid 12) := box27686_12_gram333_run0Rows.map Grid.ofRows
private theorem box27686_12_gram333_run0_eq : (box27686_12_gram329_right.bind (run row27686Orientation.signs 32 0x61a996b898b686a561a5a67575a3a693a9838573a3828732763282616321a940984021309610321086b998b661a58493a27382732173a0736072703296718041a62186217621602198402130321061a58493a27382732173807376a276327032809197419731a6216321984091402130321061a58493a273217380737032809184715371983184314031a6212130321061a587a375a3a2732173a6539143635287a175a1a471a37153714371703121303210)) = box27686_12_gram333_run0 := by decide +kernel

private def box27686_12_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram333_run0.bind (run row27686Orientation.signs 32 0x61a996b898b686a561a5a67575a3a693a9838573a3828732763282616321a940984021309610321086b998b661a58493a27382732173a0736072703296718041a62186217621602198402130321061a58493a27382732173807376a276327032809197419731a62163219840914021303210))).map Grid.toRows)
private def box27686_12_gram333_run32 : Option (Grid 12) := box27686_12_gram333_run32Rows.map Grid.ofRows
private theorem box27686_12_gram333_run32_eq : (box27686_12_gram333_run0.bind (run row27686Orientation.signs 32 0x61a996b898b686a561a5a67575a3a693a9838573a3828732763282616321a940984021309610321086b998b661a58493a27382732173a0736072703296718041a62186217621602198402130321061a58493a27382732173807376a276327032809197419731a62163219840914021303210)) = box27686_12_gram333_run32 := by decide +kernel

private def box27686_12_gram333_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram333_run32.bind (run row27686Orientation.signs 25 0x61a996b898b686a561a5a67575a3a693a9838573a3828732763282616321a940984021309610321086b998b661a58493a273))).map Grid.toRows)
private def box27686_12_gram333_run64 : Option (Grid 12) := box27686_12_gram333_run64Rows.map Grid.ofRows
private theorem box27686_12_gram333_run64_eq : (box27686_12_gram333_run32.bind (run row27686Orientation.signs 25 0x61a996b898b686a561a5a67575a3a693a9838573a3828732763282616321a940984021309610321086b998b661a58493a273)) = box27686_12_gram333_run64 := by decide +kernel

private theorem box27686_12_gram333_run : box27686_12_gram329_right.bind (run row27686Orientation.signs 89 0x61a996b898b686a561a5a67575a3a693a9838573a3828732763282616321a940984021309610321086b998b661a58493a27382732173a0736072703296718041a62186217621602198402130321061a58493a27382732173807376a276327032809197419731a6216321984091402130321061a58493a273217380737032809184715371983184314031a6212130321061a587a375a3a2732173a6539143635287a175a1a471a37153714371703121303210) = box27686_12_gram333_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x61a996b898b686a561a5a67575a3a693a9838573a3828732763282616321a940984021309610321086b998b661a58493a27382732173a0736072703296718041a62186217621602198402130321061a58493a27382732173807376a276327032809197419731a6216321984091402130321061a58493a273217380737032809184715371983184314031a6212130321061a587a375a3a2732173a6539143635287a175a1a471a37153714371703121303210 box27686_12_gram333_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x61a996b898b686a561a5a67575a3a693a9838573a3828732763282616321a940984021309610321086b998b661a58493a27382732173a0736072703296718041a62186217621602198402130321061a58493a27382732173807376a276327032809197419731a62163219840914021303210 box27686_12_gram333_run32_eq (box27686_12_gram333_run64_eq))

def box27686_12_gram333 : Tree 12 := .close 89 0x61a996b898b686a561a5a67575a3a693a9838573a3828732763282616321a940984021309610321086b998b661a58493a27382732173a0736072703296718041a62186217621602198402130321061a58493a27382732173807376a276327032809197419731a6216321984091402130321061a58493a273217380737032809184715371983184314031a6212130321061a587a375a3a2732173a6539143635287a175a1a471a37153714371703121303210
private theorem box27686_12_gram333_checked : box27686_12_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram329_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram333_run (by decide +kernel)

def box27686_12_gram329 : Tree 12 := .split 13 0x5273217321303210217321306320321060522130321052732173 1 7 (-78228204475853) box27686_12_gram330 box27686_12_gram333
private theorem box27686_12_gram329_checked : box27686_12_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram325_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram329_run box27686_12_gram329_left_eq box27686_12_gram329_right_eq box27686_12_gram330_checked box27686_12_gram333_checked

def box27686_12_gram325 : Tree 12 := .split 8 0x537150413210217375a1a47121303210 3 7 (-21694348053361) box27686_12_gram326 box27686_12_gram329
private theorem box27686_12_gram325_checked : box27686_12_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram324_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram325_run box27686_12_gram325_left_eq box27686_12_gram325_right_eq box27686_12_gram326_checked box27686_12_gram329_checked

private def box27686_12_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram324_right.bind (run row27686Orientation.signs 12 0x2130632032106052537150415273217387a175a121303210))).map Grid.toRows)
private def box27686_12_gram334_run0 : Option (Grid 12) := box27686_12_gram334_run0Rows.map Grid.ofRows
private theorem box27686_12_gram334_run0_eq : (box27686_12_gram324_right.bind (run row27686Orientation.signs 12 0x2130632032106052537150415273217387a175a121303210)) = box27686_12_gram334_run0 := by decide +kernel

private theorem box27686_12_gram334_run : box27686_12_gram324_right.bind (run row27686Orientation.signs 12 0x2130632032106052537150415273217387a175a121303210) = box27686_12_gram334_run0 :=
  box27686_12_gram334_run0_eq

private def box27686_12_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram334_run0 0 0 3 7 (-21694348053361) false).map Grid.toRows)
private def box27686_12_gram334_left : Option (Grid 12) := box27686_12_gram334_leftRows.map Grid.ofRows
private theorem box27686_12_gram334_left_eq : splitChild? row27686Orientation.signs box27686_12_gram334_run0 0 0 3 7 (-21694348053361) false = box27686_12_gram334_left := by decide +kernel

private def box27686_12_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram334_run0 0 0 3 7 (-21694348053361) true).map Grid.toRows)
private def box27686_12_gram334_right : Option (Grid 12) := box27686_12_gram334_rightRows.map Grid.ofRows
private theorem box27686_12_gram334_right_eq : splitChild? row27686Orientation.signs box27686_12_gram334_run0 0 0 3 7 (-21694348053361) true = box27686_12_gram334_right := by decide +kernel

private def box27686_12_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram334_left.bind (run row27686Orientation.signs 25 0x2130321052732173635232105273217321303210217391402130321075a32173503140312130321021739143a37153714371))).map Grid.toRows)
private def box27686_12_gram335_run0 : Option (Grid 12) := box27686_12_gram335_run0Rows.map Grid.ofRows
private theorem box27686_12_gram335_run0_eq : (box27686_12_gram334_left.bind (run row27686Orientation.signs 25 0x2130321052732173635232105273217321303210217391402130321075a32173503140312130321021739143a37153714371)) = box27686_12_gram335_run0 := by decide +kernel

private theorem box27686_12_gram335_run : box27686_12_gram334_left.bind (run row27686Orientation.signs 25 0x2130321052732173635232105273217321303210217391402130321075a32173503140312130321021739143a37153714371) = box27686_12_gram335_run0 :=
  box27686_12_gram335_run0_eq

private def box27686_12_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram335_run0 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram335_left : Option (Grid 12) := box27686_12_gram335_leftRows.map Grid.ofRows
private theorem box27686_12_gram335_left_eq : splitChild? row27686Orientation.signs box27686_12_gram335_run0 0 0 1 7 (-78228204475853) false = box27686_12_gram335_left := by decide +kernel

private def box27686_12_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram335_run0 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram335_right : Option (Grid 12) := box27686_12_gram335_rightRows.map Grid.ofRows
private theorem box27686_12_gram335_right_eq : splitChild? row27686Orientation.signs box27686_12_gram335_run0 0 0 1 7 (-78228204475853) true = box27686_12_gram335_right := by decide +kernel

private def box27686_12_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram335_left.bind (run row27686Orientation.signs 32 0x529692a3a973967395735273769295626352973163219740914021309610321061a575a392a352a3a983a973a27352732173a953a6539543914390436352605276325471a3715371437197417341703121303210))).map Grid.toRows)
private def box27686_12_gram336_run0 : Option (Grid 12) := box27686_12_gram336_run0Rows.map Grid.ofRows
private theorem box27686_12_gram336_run0_eq : (box27686_12_gram335_left.bind (run row27686Orientation.signs 32 0x529692a3a973967395735273769295626352973163219740914021309610321061a575a392a352a3a983a973a27352732173a953a6539543914390436352605276325471a3715371437197417341703121303210)) = box27686_12_gram336_run0 := by decide +kernel

private def box27686_12_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram336_run0.bind (run row27686Orientation.signs 10 0x529692a3a9739673957352737692956263529731))).map Grid.toRows)
private def box27686_12_gram336_run32 : Option (Grid 12) := box27686_12_gram336_run32Rows.map Grid.ofRows
private theorem box27686_12_gram336_run32_eq : (box27686_12_gram336_run0.bind (run row27686Orientation.signs 10 0x529692a3a9739673957352737692956263529731)) = box27686_12_gram336_run32 := by decide +kernel

private theorem box27686_12_gram336_run : box27686_12_gram335_left.bind (run row27686Orientation.signs 42 0x529692a3a973967395735273769295626352973163219740914021309610321061a575a392a352a3a983a973a27352732173a953a6539543914390436352605276325471a3715371437197417341703121303210) = box27686_12_gram336_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x529692a3a973967395735273769295626352973163219740914021309610321061a575a392a352a3a983a973a27352732173a953a6539543914390436352605276325471a3715371437197417341703121303210 box27686_12_gram336_run0_eq (box27686_12_gram336_run32_eq)

def box27686_12_gram336 : Tree 12 := .close 42 0x529692a3a973967395735273769295626352973163219740914021309610321061a575a392a352a3a983a973a27352732173a953a6539543914390436352605276325471a3715371437197417341703121303210
private theorem box27686_12_gram336_checked : box27686_12_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram335_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram336_run (by decide +kernel)

private def box27686_12_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram335_right.bind (run row27686Orientation.signs 25 0x769396736352763276216321974021309610321061a552a3a2732173a6537653904360527032a37153714371974170316321))).map Grid.toRows)
private def box27686_12_gram337_run0 : Option (Grid 12) := box27686_12_gram337_run0Rows.map Grid.ofRows
private theorem box27686_12_gram337_run0_eq : (box27686_12_gram335_right.bind (run row27686Orientation.signs 25 0x769396736352763276216321974021309610321061a552a3a2732173a6537653904360527032a37153714371974170316321)) = box27686_12_gram337_run0 := by decide +kernel

private theorem box27686_12_gram337_run : box27686_12_gram335_right.bind (run row27686Orientation.signs 25 0x769396736352763276216321974021309610321061a552a3a2732173a6537653904360527032a37153714371974170316321) = box27686_12_gram337_run0 :=
  box27686_12_gram337_run0_eq

def box27686_12_gram337 : Tree 12 := .close 25 0x769396736352763276216321974021309610321061a552a3a2732173a6537653904360527032a37153714371974170316321
private theorem box27686_12_gram337_checked : box27686_12_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram335_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram337_run (by decide +kernel)

def box27686_12_gram335 : Tree 12 := .split 25 0x2130321052732173635232105273217321303210217391402130321075a32173503140312130321021739143a37153714371 1 7 (-78228204475853) box27686_12_gram336 box27686_12_gram337
private theorem box27686_12_gram335_checked : box27686_12_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram334_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram335_run box27686_12_gram335_left_eq box27686_12_gram335_right_eq box27686_12_gram336_checked box27686_12_gram337_checked

private def box27686_12_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram334_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173a621321061a5a6212130321061a5a2732173a62121303210a27321732130321061a52173a6536352213032108573527321732130321087a375a32173a371))).map Grid.toRows)
private def box27686_12_gram338_run0 : Option (Grid 12) := box27686_12_gram338_run0Rows.map Grid.ofRows
private theorem box27686_12_gram338_run0_eq : (box27686_12_gram334_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173a621321061a5a6212130321061a5a2732173a62121303210a27321732130321061a52173a6536352213032108573527321732130321087a375a32173a371)) = box27686_12_gram338_run0 := by decide +kernel

private def box27686_12_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram338_run0.bind (run row27686Orientation.signs 14 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a273))).map Grid.toRows)
private def box27686_12_gram338_run32 : Option (Grid 12) := box27686_12_gram338_run32Rows.map Grid.ofRows
private theorem box27686_12_gram338_run32_eq : (box27686_12_gram338_run0.bind (run row27686Orientation.signs 14 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a273)) = box27686_12_gram338_run32 := by decide +kernel

private theorem box27686_12_gram338_run : box27686_12_gram334_right.bind (run row27686Orientation.signs 46 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173a621321061a5a6212130321061a5a2732173a62121303210a27321732130321061a52173a6536352213032108573527321732130321087a375a32173a371) = box27686_12_gram338_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173a621321061a5a6212130321061a5a2732173a62121303210a27321732130321061a52173a6536352213032108573527321732130321087a375a32173a371 box27686_12_gram338_run0_eq (box27686_12_gram338_run32_eq)

private def box27686_12_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram338_run32 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram338_left : Option (Grid 12) := box27686_12_gram338_leftRows.map Grid.ofRows
private theorem box27686_12_gram338_left_eq : splitChild? row27686Orientation.signs box27686_12_gram338_run32 0 0 1 7 (-78228204475853) false = box27686_12_gram338_left := by decide +kernel

private def box27686_12_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram338_run32 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram338_right : Option (Grid 12) := box27686_12_gram338_rightRows.map Grid.ofRows
private theorem box27686_12_gram338_right_eq : splitChild? row27686Orientation.signs box27686_12_gram338_run32 0 0 1 7 (-78228204475853) true = box27686_12_gram338_right := by decide +kernel

private def box27686_12_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram338_left.bind (run row27686Orientation.signs 32 0x869196819861862161909140961086b996b898b6908398738261804186219740961086b961a5849398738273605297418741a6219840914021309610321061a58493a2735273217380739043605250314031a6219840321061a587a375a38493a27352732173807398539543914375a184715471a371537143717031a62121303210))).map Grid.toRows)
private def box27686_12_gram339_run0 : Option (Grid 12) := box27686_12_gram339_run0Rows.map Grid.ofRows
private theorem box27686_12_gram339_run0_eq : (box27686_12_gram338_left.bind (run row27686Orientation.signs 32 0x869196819861862161909140961086b996b898b6908398738261804186219740961086b961a5849398738273605297418741a6219840914021309610321061a58493a2735273217380739043605250314031a6219840321061a587a375a38493a27352732173807398539543914375a184715471a371537143717031a62121303210)) = box27686_12_gram339_run0 := by decide +kernel

private def box27686_12_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram339_run0.bind (run row27686Orientation.signs 32 0x869196819861862161909140961086b996b898b6908398738261804186219740961086b961a5849398738273605297418741a6219840914021309610321061a58493))).map Grid.toRows)
private def box27686_12_gram339_run32 : Option (Grid 12) := box27686_12_gram339_run32Rows.map Grid.ofRows
private theorem box27686_12_gram339_run32_eq : (box27686_12_gram339_run0.bind (run row27686Orientation.signs 32 0x869196819861862161909140961086b996b898b6908398738261804186219740961086b961a5849398738273605297418741a6219840914021309610321061a58493)) = box27686_12_gram339_run32 := by decide +kernel

private def box27686_12_gram339_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram339_run32.bind (run row27686Orientation.signs 1 0x8691))).map Grid.toRows)
private def box27686_12_gram339_run64 : Option (Grid 12) := box27686_12_gram339_run64Rows.map Grid.ofRows
private theorem box27686_12_gram339_run64_eq : (box27686_12_gram339_run32.bind (run row27686Orientation.signs 1 0x8691)) = box27686_12_gram339_run64 := by decide +kernel

private theorem box27686_12_gram339_run : box27686_12_gram338_left.bind (run row27686Orientation.signs 65 0x869196819861862161909140961086b996b898b6908398738261804186219740961086b961a5849398738273605297418741a6219840914021309610321061a58493a2735273217380739043605250314031a6219840321061a587a375a38493a27352732173807398539543914375a184715471a371537143717031a62121303210) = box27686_12_gram339_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x869196819861862161909140961086b996b898b6908398738261804186219740961086b961a5849398738273605297418741a6219840914021309610321061a58493a2735273217380739043605250314031a6219840321061a587a375a38493a27352732173807398539543914375a184715471a371537143717031a62121303210 box27686_12_gram339_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x869196819861862161909140961086b996b898b6908398738261804186219740961086b961a5849398738273605297418741a6219840914021309610321061a58493 box27686_12_gram339_run32_eq (box27686_12_gram339_run64_eq))

def box27686_12_gram339 : Tree 12 := .close 65 0x869196819861862161909140961086b996b898b6908398738261804186219740961086b961a5849398738273605297418741a6219840914021309610321061a58493a2735273217380739043605250314031a6219840321061a587a375a38493a27352732173807398539543914375a184715471a371537143717031a62121303210
private theorem box27686_12_gram339_checked : box27686_12_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram338_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram339_run (by decide +kernel)

private def box27686_12_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram338_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a586a563a59574a693a9539753637295626352967197419731a6217621a940984091402130321061a592a384938573a27352732173a0737032847154714031a621a9402130321087a375a3a2732173a073807398537653954391437032a471a371537143717031))).map Grid.toRows)
private def box27686_12_gram340_run0 : Option (Grid 12) := box27686_12_gram340_run0Rows.map Grid.ofRows
private theorem box27686_12_gram340_run0_eq : (box27686_12_gram338_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a586a563a59574a693a9539753637295626352967197419731a6217621a940984091402130321061a592a384938573a27352732173a0737032847154714031a621a9402130321087a375a3a2732173a073807398537653954391437032a471a371537143717031)) = box27686_12_gram340_run0 := by decide +kernel

private def box27686_12_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram340_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696a586a563a59574a693a9539753637295626352967197419731a6217621a9409840914021303210))).map Grid.toRows)
private def box27686_12_gram340_run32 : Option (Grid 12) := box27686_12_gram340_run32Rows.map Grid.ofRows
private theorem box27686_12_gram340_run32_eq : (box27686_12_gram340_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696a586a563a59574a693a9539753637295626352967197419731a6217621a9409840914021303210)) = box27686_12_gram340_run32 := by decide +kernel

private theorem box27686_12_gram340_run : box27686_12_gram338_right.bind (run row27686Orientation.signs 56 0x63b996b8b39898b696a586a563a59574a693a9539753637295626352967197419731a6217621a940984091402130321061a592a384938573a27352732173a0737032847154714031a621a9402130321087a375a3a2732173a073807398537653954391437032a471a371537143717031) = box27686_12_gram340_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b696a586a563a59574a693a9539753637295626352967197419731a6217621a940984091402130321061a592a384938573a27352732173a0737032847154714031a621a9402130321087a375a3a2732173a073807398537653954391437032a471a371537143717031 box27686_12_gram340_run0_eq (box27686_12_gram340_run32_eq)

def box27686_12_gram340 : Tree 12 := .close 56 0x63b996b8b39898b696a586a563a59574a693a9539753637295626352967197419731a6217621a940984091402130321061a592a384938573a27352732173a0737032847154714031a621a9402130321087a375a3a2732173a073807398537653954391437032a471a371537143717031
private theorem box27686_12_gram340_checked : box27686_12_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram338_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram340_run (by decide +kernel)

def box27686_12_gram338 : Tree 12 := .split 46 0x61a5a2732173a6212130321061a5a2732173a6212130321061a5a2732173a621321061a5a6212130321061a5a2732173a62121303210a27321732130321061a52173a6536352213032108573527321732130321087a375a32173a371 1 7 (-78228204475853) box27686_12_gram339 box27686_12_gram340
private theorem box27686_12_gram338_checked : box27686_12_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram334_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram338_run box27686_12_gram338_left_eq box27686_12_gram338_right_eq box27686_12_gram339_checked box27686_12_gram340_checked

def box27686_12_gram334 : Tree 12 := .split 12 0x2130632032106052537150415273217387a175a121303210 3 7 (-21694348053361) box27686_12_gram335 box27686_12_gram338
private theorem box27686_12_gram334_checked : box27686_12_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram324_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram334_run box27686_12_gram334_left_eq box27686_12_gram334_right_eq box27686_12_gram335_checked box27686_12_gram338_checked

def box27686_12_gram324 : Tree 12 := .split 18 0x217332105031923021302173a953954354715371954184314031327075a1547143717031 1 10 (136392300865726) box27686_12_gram325 box27686_12_gram334
theorem box27686_12_gram324_checked : box27686_12_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram300_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram324_run box27686_12_gram324_left_eq box27686_12_gram324_right_eq box27686_12_gram325_checked box27686_12_gram334_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
