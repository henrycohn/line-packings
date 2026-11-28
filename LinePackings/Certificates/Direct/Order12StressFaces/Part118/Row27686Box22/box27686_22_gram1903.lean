module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1875_right.bind (run row27686Orientation.signs 3 0x61a575a1a471))).map Grid.toRows)
private def box27686_22_gram1903_run0 : Option (Grid 12) := box27686_22_gram1903_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1903_run0_eq : (box27686_22_gram1875_right.bind (run row27686Orientation.signs 3 0x61a575a1a471)) = box27686_22_gram1903_run0 := by decide +kernel

private theorem box27686_22_gram1903_run : box27686_22_gram1875_right.bind (run row27686Orientation.signs 3 0x61a575a1a471) = box27686_22_gram1903_run0 :=
  box27686_22_gram1903_run0_eq

private def box27686_22_gram1903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1903_run0 0 0 3 7 (101378774236981) false).map Grid.toRows)
private def box27686_22_gram1903_left : Option (Grid 12) := box27686_22_gram1903_leftRows.map Grid.ofRows
private theorem box27686_22_gram1903_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1903_run0 0 0 3 7 (101378774236981) false = box27686_22_gram1903_left := by decide +kernel

private def box27686_22_gram1903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1903_run0 0 0 3 7 (101378774236981) true).map Grid.toRows)
private def box27686_22_gram1903_right : Option (Grid 12) := box27686_22_gram1903_rightRows.map Grid.ofRows
private theorem box27686_22_gram1903_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1903_run0 0 0 3 7 (101378774236981) true = box27686_22_gram1903_right := by decide +kernel

private def box27686_22_gram1904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1903_left.bind (run row27686Orientation.signs 5 0x327043a7a273a3717031))).map Grid.toRows)
private def box27686_22_gram1904_run0 : Option (Grid 12) := box27686_22_gram1904_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1904_run0_eq : (box27686_22_gram1903_left.bind (run row27686Orientation.signs 5 0x327043a7a273a3717031)) = box27686_22_gram1904_run0 := by decide +kernel

private theorem box27686_22_gram1904_run : box27686_22_gram1903_left.bind (run row27686Orientation.signs 5 0x327043a7a273a3717031) = box27686_22_gram1904_run0 :=
  box27686_22_gram1904_run0_eq

private def box27686_22_gram1904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1904_run0 0 0 1 7 (-59722300216938) false).map Grid.toRows)
private def box27686_22_gram1904_left : Option (Grid 12) := box27686_22_gram1904_leftRows.map Grid.ofRows
private theorem box27686_22_gram1904_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1904_run0 0 0 1 7 (-59722300216938) false = box27686_22_gram1904_left := by decide +kernel

private def box27686_22_gram1904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1904_run0 0 0 1 7 (-59722300216938) true).map Grid.toRows)
private def box27686_22_gram1904_right : Option (Grid 12) := box27686_22_gram1904_rightRows.map Grid.ofRows
private theorem box27686_22_gram1904_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1904_run0 0 0 1 7 (-59722300216938) true = box27686_22_gram1904_right := by decide +kernel

private def box27686_22_gram1905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1904_left.bind (run row27686Orientation.signs 16 0x213032705371705154314231213032a78073504375a15471a371437175317031))).map Grid.toRows)
private def box27686_22_gram1905_run0 : Option (Grid 12) := box27686_22_gram1905_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1905_run0_eq : (box27686_22_gram1904_left.bind (run row27686Orientation.signs 16 0x213032705371705154314231213032a78073504375a15471a371437175317031)) = box27686_22_gram1905_run0 := by decide +kernel

private theorem box27686_22_gram1905_run : box27686_22_gram1904_left.bind (run row27686Orientation.signs 16 0x213032705371705154314231213032a78073504375a15471a371437175317031) = box27686_22_gram1905_run0 :=
  box27686_22_gram1905_run0_eq

private def box27686_22_gram1905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1905_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1905_left : Option (Grid 12) := box27686_22_gram1905_leftRows.map Grid.ofRows
private theorem box27686_22_gram1905_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1905_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1905_left := by decide +kernel

private def box27686_22_gram1905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1905_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1905_right : Option (Grid 12) := box27686_22_gram1905_rightRows.map Grid.ofRows
private theorem box27686_22_gram1905_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1905_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1905_right := by decide +kernel

private def box27686_22_gram1906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1905_left.bind (run row27686Orientation.signs 32 0x21a7a2838261213086b996b898b661a59675a6718621762198a082a032a0a940974086b99675617581939753954391439571a271a45154314031762198a0a940213043a732a761a576539143a3514351a0515031a6213270974061a597535471537170514031a621632043a775a1a471a271))).map Grid.toRows)
private def box27686_22_gram1906_run0 : Option (Grid 12) := box27686_22_gram1906_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1906_run0_eq : (box27686_22_gram1905_left.bind (run row27686Orientation.signs 32 0x21a7a2838261213086b996b898b661a59675a6718621762198a082a032a0a940974086b99675617581939753954391439571a271a45154314031762198a0a940213043a732a761a576539143a3514351a0515031a6213270974061a597535471537170514031a621632043a775a1a471a271)) = box27686_22_gram1906_run0 := by decide +kernel

private def box27686_22_gram1906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1906_run0.bind (run row27686Orientation.signs 25 0x21a7a2838261213086b996b898b661a59675a6718621762198a082a032a0a940974086b99675617581939753954391439571))).map Grid.toRows)
private def box27686_22_gram1906_run32 : Option (Grid 12) := box27686_22_gram1906_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1906_run32_eq : (box27686_22_gram1906_run0.bind (run row27686Orientation.signs 25 0x21a7a2838261213086b996b898b661a59675a6718621762198a082a032a0a940974086b99675617581939753954391439571)) = box27686_22_gram1906_run32 := by decide +kernel

private theorem box27686_22_gram1906_run : box27686_22_gram1905_left.bind (run row27686Orientation.signs 57 0x21a7a2838261213086b996b898b661a59675a6718621762198a082a032a0a940974086b99675617581939753954391439571a271a45154314031762198a0a940213043a732a761a576539143a3514351a0515031a6213270974061a597535471537170514031a621632043a775a1a471a271) = box27686_22_gram1906_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x21a7a2838261213086b996b898b661a59675a6718621762198a082a032a0a940974086b99675617581939753954391439571a271a45154314031762198a0a940213043a732a761a576539143a3514351a0515031a6213270974061a597535471537170514031a621632043a775a1a471a271 box27686_22_gram1906_run0_eq (box27686_22_gram1906_run32_eq)

def box27686_22_gram1906 : Tree 12 := .close 57 0x21a7a2838261213086b996b898b661a59675a6718621762198a082a032a0a940974086b99675617581939753954391439571a271a45154314031762198a0a940213043a732a761a576539143a3514351a0515031a6213270974061a597535471537170514031a621632043a775a1a471a271
private theorem box27686_22_gram1906_checked : box27686_22_gram1906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1905_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1906_run (by decide +kernel)

private def box27686_22_gram1907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1905_right.bind (run row27686Orientation.signs 13 0x7241423143212130321021744271213042a732a7a271a451a351))).map Grid.toRows)
private def box27686_22_gram1907_run0 : Option (Grid 12) := box27686_22_gram1907_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1907_run0_eq : (box27686_22_gram1905_right.bind (run row27686Orientation.signs 13 0x7241423143212130321021744271213042a732a7a271a451a351)) = box27686_22_gram1907_run0 := by decide +kernel

private theorem box27686_22_gram1907_run : box27686_22_gram1905_right.bind (run row27686Orientation.signs 13 0x7241423143212130321021744271213042a732a7a271a451a351) = box27686_22_gram1907_run0 :=
  box27686_22_gram1907_run0_eq

def box27686_22_gram1907 : Tree 12 := .close 13 0x7241423143212130321021744271213042a732a7a271a451a351
private theorem box27686_22_gram1907_checked : box27686_22_gram1907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1905_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1907_run (by decide +kernel)

def box27686_22_gram1905 : Tree 12 := .split 16 0x213032705371705154314231213032a78073504375a15471a371437175317031 1 10 (150992513048507) box27686_22_gram1906 box27686_22_gram1907
private theorem box27686_22_gram1905_checked : box27686_22_gram1905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1904_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1905_run box27686_22_gram1905_left_eq box27686_22_gram1905_right_eq box27686_22_gram1906_checked box27686_22_gram1907_checked

private def box27686_22_gram1908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1904_right.bind (run row27686Orientation.signs 25 0x764264316352632042a76472a27152714271602121305273a073423140313270213032a7607275a1a471a371537143717031))).map Grid.toRows)
private def box27686_22_gram1908_run0 : Option (Grid 12) := box27686_22_gram1908_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1908_run0_eq : (box27686_22_gram1904_right.bind (run row27686Orientation.signs 25 0x764264316352632042a76472a27152714271602121305273a073423140313270213032a7607275a1a471a371537143717031)) = box27686_22_gram1908_run0 := by decide +kernel

private theorem box27686_22_gram1908_run : box27686_22_gram1904_right.bind (run row27686Orientation.signs 25 0x764264316352632042a76472a27152714271602121305273a073423140313270213032a7607275a1a471a371537143717031) = box27686_22_gram1908_run0 :=
  box27686_22_gram1908_run0_eq

private def box27686_22_gram1908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1908_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1908_left : Option (Grid 12) := box27686_22_gram1908_leftRows.map Grid.ofRows
private theorem box27686_22_gram1908_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1908_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1908_left := by decide +kernel

private def box27686_22_gram1908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1908_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1908_right : Option (Grid 12) := box27686_22_gram1908_rightRows.map Grid.ofRows
private theorem box27686_22_gram1908_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1908_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1908_right := by decide +kernel

private def box27686_22_gram1909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1908_left.bind (run row27686Orientation.signs 32 0x96b898b686a585a385739643a372a671967164717621a321632198402130321084a721a761a587a380a3a372a671a27176212130321021a761759753a0725371a27176212130321021a761a587a175a1a471a271a621))).map Grid.toRows)
private def box27686_22_gram1909_run0 : Option (Grid 12) := box27686_22_gram1909_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1909_run0_eq : (box27686_22_gram1908_left.bind (run row27686Orientation.signs 32 0x96b898b686a585a385739643a372a671967164717621a321632198402130321084a721a761a587a380a3a372a671a27176212130321021a761759753a0725371a27176212130321021a761a587a175a1a471a271a621)) = box27686_22_gram1909_run0 := by decide +kernel

private def box27686_22_gram1909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1909_run0.bind (run row27686Orientation.signs 11 0x96b898b686a585a385739643a372a671967164717621))).map Grid.toRows)
private def box27686_22_gram1909_run32 : Option (Grid 12) := box27686_22_gram1909_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1909_run32_eq : (box27686_22_gram1909_run0.bind (run row27686Orientation.signs 11 0x96b898b686a585a385739643a372a671967164717621)) = box27686_22_gram1909_run32 := by decide +kernel

private theorem box27686_22_gram1909_run : box27686_22_gram1908_left.bind (run row27686Orientation.signs 43 0x96b898b686a585a385739643a372a671967164717621a321632198402130321084a721a761a587a380a3a372a671a27176212130321021a761759753a0725371a27176212130321021a761a587a175a1a471a271a621) = box27686_22_gram1909_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b686a585a385739643a372a671967164717621a321632198402130321084a721a761a587a380a3a372a671a27176212130321021a761759753a0725371a27176212130321021a761a587a175a1a471a271a621 box27686_22_gram1909_run0_eq (box27686_22_gram1909_run32_eq)

def box27686_22_gram1909 : Tree 12 := .close 43 0x96b898b686a585a385739643a372a671967164717621a321632198402130321084a721a761a587a380a3a372a671a27176212130321021a761759753a0725371a27176212130321021a761a587a175a1a471a271a621
private theorem box27686_22_gram1909_checked : box27686_22_gram1909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1908_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1909_run (by decide +kernel)

private def box27686_22_gram1910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1908_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_22_gram1910_run0 : Option (Grid 12) := box27686_22_gram1910_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1910_run0_eq : (box27686_22_gram1908_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_22_gram1910_run0 := by decide +kernel

private theorem box27686_22_gram1910_run : box27686_22_gram1908_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_22_gram1910_run0 :=
  box27686_22_gram1910_run0_eq

def box27686_22_gram1910 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_22_gram1910_checked : box27686_22_gram1910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1908_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1910_run (by decide +kernel)

def box27686_22_gram1908 : Tree 12 := .split 25 0x764264316352632042a76472a27152714271602121305273a073423140313270213032a7607275a1a471a371537143717031 1 10 (150992513048507) box27686_22_gram1909 box27686_22_gram1910
private theorem box27686_22_gram1908_checked : box27686_22_gram1908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1904_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1908_run box27686_22_gram1908_left_eq box27686_22_gram1908_right_eq box27686_22_gram1909_checked box27686_22_gram1910_checked

def box27686_22_gram1904 : Tree 12 := .split 5 0x327043a7a273a3717031 1 7 (-59722300216938) box27686_22_gram1905 box27686_22_gram1908
private theorem box27686_22_gram1904_checked : box27686_22_gram1904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1903_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1904_run box27686_22_gram1904_left_eq box27686_22_gram1904_right_eq box27686_22_gram1905_checked box27686_22_gram1908_checked

private def box27686_22_gram1911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1903_right.bind (run row27686Orientation.signs 11 0x3210213032102130321032a7a3512130a273a3715371))).map Grid.toRows)
private def box27686_22_gram1911_run0 : Option (Grid 12) := box27686_22_gram1911_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1911_run0_eq : (box27686_22_gram1903_right.bind (run row27686Orientation.signs 11 0x3210213032102130321032a7a3512130a273a3715371)) = box27686_22_gram1911_run0 := by decide +kernel

private theorem box27686_22_gram1911_run : box27686_22_gram1903_right.bind (run row27686Orientation.signs 11 0x3210213032102130321032a7a3512130a273a3715371) = box27686_22_gram1911_run0 :=
  box27686_22_gram1911_run0_eq

private def box27686_22_gram1911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1911_run0 0 0 1 7 (-59722300216938) false).map Grid.toRows)
private def box27686_22_gram1911_left : Option (Grid 12) := box27686_22_gram1911_leftRows.map Grid.ofRows
private theorem box27686_22_gram1911_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1911_run0 0 0 1 7 (-59722300216938) false = box27686_22_gram1911_left := by decide +kernel

private def box27686_22_gram1911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1911_run0 0 0 1 7 (-59722300216938) true).map Grid.toRows)
private def box27686_22_gram1911_right : Option (Grid 12) := box27686_22_gram1911_rightRows.map Grid.ofRows
private theorem box27686_22_gram1911_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1911_run0 0 0 1 7 (-59722300216938) true = box27686_22_gram1911_right := by decide +kernel

private def box27686_22_gram1912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1911_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_22_gram1912_run0 : Option (Grid 12) := box27686_22_gram1912_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1912_run0_eq : (box27686_22_gram1911_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_22_gram1912_run0 := by decide +kernel

private theorem box27686_22_gram1912_run : box27686_22_gram1911_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_22_gram1912_run0 :=
  box27686_22_gram1912_run0_eq

def box27686_22_gram1912 : Tree 12 := .close 2 0xa1757531
private theorem box27686_22_gram1912_checked : box27686_22_gram1912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1911_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1912_run (by decide +kernel)

private def box27686_22_gram1913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1911_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a372a271a3212130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_22_gram1913_run0 : Option (Grid 12) := box27686_22_gram1913_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1913_run0_eq : (box27686_22_gram1911_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a372a271a3212130321021a7a271213032a7a371)) = box27686_22_gram1913_run0 := by decide +kernel

private theorem box27686_22_gram1913_run : box27686_22_gram1911_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a372a271a3212130321021a7a271213032a7a371) = box27686_22_gram1913_run0 :=
  box27686_22_gram1913_run0_eq

def box27686_22_gram1913 : Tree 12 := .close 14 0x321032a721a7a273a372a271a3212130321021a7a271213032a7a371
private theorem box27686_22_gram1913_checked : box27686_22_gram1913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1911_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1913_run (by decide +kernel)

def box27686_22_gram1911 : Tree 12 := .split 11 0x3210213032102130321032a7a3512130a273a3715371 1 7 (-59722300216938) box27686_22_gram1912 box27686_22_gram1913
private theorem box27686_22_gram1911_checked : box27686_22_gram1911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1903_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1911_run box27686_22_gram1911_left_eq box27686_22_gram1911_right_eq box27686_22_gram1912_checked box27686_22_gram1913_checked

def box27686_22_gram1903 : Tree 12 := .split 3 0x61a575a1a471 3 7 (101378774236981) box27686_22_gram1904 box27686_22_gram1911
theorem box27686_22_gram1903_checked : box27686_22_gram1903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1875_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1903_run box27686_22_gram1903_left_eq box27686_22_gram1903_right_eq box27686_22_gram1904_checked box27686_22_gram1911_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
