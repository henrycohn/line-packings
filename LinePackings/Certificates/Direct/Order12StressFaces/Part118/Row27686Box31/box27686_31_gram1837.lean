module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram1837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1807_right.bind (run row27686Orientation.signs 10 0x983092738173807387a1a0739143437132717031))).map Grid.toRows)
private def box27686_31_gram1837_run0 : Option (Grid 12) := box27686_31_gram1837_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1837_run0_eq : (box27686_31_gram1807_right.bind (run row27686Orientation.signs 10 0x983092738173807387a1a0739143437132717031)) = box27686_31_gram1837_run0 := by decide +kernel

private theorem box27686_31_gram1837_run : box27686_31_gram1807_right.bind (run row27686Orientation.signs 10 0x983092738173807387a1a0739143437132717031) = box27686_31_gram1837_run0 :=
  box27686_31_gram1837_run0_eq

private def box27686_31_gram1837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1837_run0 0 0 1 10 (64039745413261) false).map Grid.toRows)
private def box27686_31_gram1837_left : Option (Grid 12) := box27686_31_gram1837_leftRows.map Grid.ofRows
private theorem box27686_31_gram1837_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1837_run0 0 0 1 10 (64039745413261) false = box27686_31_gram1837_left := by decide +kernel

private def box27686_31_gram1837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1837_run0 0 0 1 10 (64039745413261) true).map Grid.toRows)
private def box27686_31_gram1837_right : Option (Grid 12) := box27686_31_gram1837_rightRows.map Grid.ofRows
private theorem box27686_31_gram1837_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1837_run0 0 0 1 10 (64039745413261) true = box27686_31_gram1837_right := by decide +kernel

private def box27686_31_gram1838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1837_left.bind (run row27686Orientation.signs 20 0xb183918381738073637287a182a1b398983190313270b0a8b193a983b78397839183817387a1a081))).map Grid.toRows)
private def box27686_31_gram1838_run0 : Option (Grid 12) := box27686_31_gram1838_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1838_run0_eq : (box27686_31_gram1837_left.bind (run row27686Orientation.signs 20 0xb183918381738073637287a182a1b398983190313270b0a8b193a983b78397839183817387a1a081)) = box27686_31_gram1838_run0 := by decide +kernel

private theorem box27686_31_gram1838_run : box27686_31_gram1837_left.bind (run row27686Orientation.signs 20 0xb183918381738073637287a182a1b398983190313270b0a8b193a983b78397839183817387a1a081) = box27686_31_gram1838_run0 :=
  box27686_31_gram1838_run0_eq

private def box27686_31_gram1838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1838_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram1838_left : Option (Grid 12) := box27686_31_gram1838_leftRows.map Grid.ofRows
private theorem box27686_31_gram1838_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1838_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram1838_left := by decide +kernel

private def box27686_31_gram1838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1838_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram1838_right : Option (Grid 12) := box27686_31_gram1838_rightRows.map Grid.ofRows
private theorem box27686_31_gram1838_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1838_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram1838_right := by decide +kernel

private def box27686_31_gram1839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1838_left.bind (run row27686Orientation.signs 31 0xb072b781b281b081b180b198b0989174819397838073b07287a1b781b281708198312130b1979174978391838273817387a1b78182713271974187317031))).map Grid.toRows)
private def box27686_31_gram1839_run0 : Option (Grid 12) := box27686_31_gram1839_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1839_run0_eq : (box27686_31_gram1838_left.bind (run row27686Orientation.signs 31 0xb072b781b281b081b180b198b0989174819397838073b07287a1b781b281708198312130b1979174978391838273817387a1b78182713271974187317031)) = box27686_31_gram1839_run0 := by decide +kernel

private theorem box27686_31_gram1839_run : box27686_31_gram1838_left.bind (run row27686Orientation.signs 31 0xb072b781b281b081b180b198b0989174819397838073b07287a1b781b281708198312130b1979174978391838273817387a1b78182713271974187317031) = box27686_31_gram1839_run0 :=
  box27686_31_gram1839_run0_eq

def box27686_31_gram1839 : Tree 12 := .close 31 0xb072b781b281b081b180b198b0989174819397838073b07287a1b781b281708198312130b1979174978391838273817387a1b78182713271974187317031
private theorem box27686_31_gram1839_checked : box27686_31_gram1839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1838_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1839_run (by decide +kernel)

private def box27686_31_gram1840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1838_right.bind (run row27686Orientation.signs 32 0x60737653637060737653637060737653637060737653b7816370b1977653b78192a06370b19760737653a27121736372b781a0816371537132706175a98397837653607287a175a17081a971a37197317031))).map Grid.toRows)
private def box27686_31_gram1840_run0 : Option (Grid 12) := box27686_31_gram1840_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1840_run0_eq : (box27686_31_gram1838_right.bind (run row27686Orientation.signs 32 0x60737653637060737653637060737653637060737653b7816370b1977653b78192a06370b19760737653a27121736372b781a0816371537132706175a98397837653607287a175a17081a971a37197317031)) = box27686_31_gram1840_run0 := by decide +kernel

private def box27686_31_gram1840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1840_run0.bind (run row27686Orientation.signs 9 0x607376536370607376536370607376536370))).map Grid.toRows)
private def box27686_31_gram1840_run32 : Option (Grid 12) := box27686_31_gram1840_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1840_run32_eq : (box27686_31_gram1840_run0.bind (run row27686Orientation.signs 9 0x607376536370607376536370607376536370)) = box27686_31_gram1840_run32 := by decide +kernel

private theorem box27686_31_gram1840_run : box27686_31_gram1838_right.bind (run row27686Orientation.signs 41 0x60737653637060737653637060737653637060737653b7816370b1977653b78192a06370b19760737653a27121736372b781a0816371537132706175a98397837653607287a175a17081a971a37197317031) = box27686_31_gram1840_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x60737653637060737653637060737653637060737653b7816370b1977653b78192a06370b19760737653a27121736372b781a0816371537132706175a98397837653607287a175a17081a971a37197317031 box27686_31_gram1840_run0_eq (box27686_31_gram1840_run32_eq)

private def box27686_31_gram1840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1840_run32 0 0 3 7 (110109546295297) false).map Grid.toRows)
private def box27686_31_gram1840_left : Option (Grid 12) := box27686_31_gram1840_leftRows.map Grid.ofRows
private theorem box27686_31_gram1840_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1840_run32 0 0 3 7 (110109546295297) false = box27686_31_gram1840_left := by decide +kernel

private def box27686_31_gram1840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1840_run32 0 0 3 7 (110109546295297) true).map Grid.toRows)
private def box27686_31_gram1840_right : Option (Grid 12) := box27686_31_gram1840_rightRows.map Grid.ofRows
private theorem box27686_31_gram1840_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1840_run32 0 0 3 7 (110109546295297) true = box27686_31_gram1840_right := by decide +kernel

private def box27686_31_gram1841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1840_left.bind (run row27686Orientation.signs 32 0x91739781983198b08073b06287a1b281218060b8b098b19782b6978391838673827381738073b062763287a1b781b28198319731903121a063703270b297b1979783918382738173a073607360727632a371703163703270))).map Grid.toRows)
private def box27686_31_gram1841_run0 : Option (Grid 12) := box27686_31_gram1841_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1841_run0_eq : (box27686_31_gram1840_left.bind (run row27686Orientation.signs 32 0x91739781983198b08073b06287a1b281218060b8b098b19782b6978391838673827381738073b062763287a1b781b28198319731903121a063703270b297b1979783918382738173a073607360727632a371703163703270)) = box27686_31_gram1841_run0 := by decide +kernel

private def box27686_31_gram1841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1841_run0.bind (run row27686Orientation.signs 12 0x91739781983198b08073b06287a1b281218060b8b098b197))).map Grid.toRows)
private def box27686_31_gram1841_run32 : Option (Grid 12) := box27686_31_gram1841_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1841_run32_eq : (box27686_31_gram1841_run0.bind (run row27686Orientation.signs 12 0x91739781983198b08073b06287a1b281218060b8b098b197)) = box27686_31_gram1841_run32 := by decide +kernel

private theorem box27686_31_gram1841_run : box27686_31_gram1840_left.bind (run row27686Orientation.signs 44 0x91739781983198b08073b06287a1b281218060b8b098b19782b6978391838673827381738073b062763287a1b781b28198319731903121a063703270b297b1979783918382738173a073607360727632a371703163703270) = box27686_31_gram1841_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x91739781983198b08073b06287a1b281218060b8b098b19782b6978391838673827381738073b062763287a1b781b28198319731903121a063703270b297b1979783918382738173a073607360727632a371703163703270 box27686_31_gram1841_run0_eq (box27686_31_gram1841_run32_eq)

def box27686_31_gram1841 : Tree 12 := .close 44 0x91739781983198b08073b06287a1b281218060b8b098b19782b6978391838673827381738073b062763287a1b781b28198319731903121a063703270b297b1979783918382738173a073607360727632a371703163703270
private theorem box27686_31_gram1841_checked : box27686_31_gram1841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1840_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1841_run (by decide +kernel)

private def box27686_31_gram1842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1840_right.bind (run row27686Orientation.signs 18 0x98b0b0988073b072b781b28170819831b297b1979783918382738173b781973187317031))).map Grid.toRows)
private def box27686_31_gram1842_run0 : Option (Grid 12) := box27686_31_gram1842_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1842_run0_eq : (box27686_31_gram1840_right.bind (run row27686Orientation.signs 18 0x98b0b0988073b072b781b28170819831b297b1979783918382738173b781973187317031)) = box27686_31_gram1842_run0 := by decide +kernel

private theorem box27686_31_gram1842_run : box27686_31_gram1840_right.bind (run row27686Orientation.signs 18 0x98b0b0988073b072b781b28170819831b297b1979783918382738173b781973187317031) = box27686_31_gram1842_run0 :=
  box27686_31_gram1842_run0_eq

def box27686_31_gram1842 : Tree 12 := .close 18 0x98b0b0988073b072b781b28170819831b297b1979783918382738173b781973187317031
private theorem box27686_31_gram1842_checked : box27686_31_gram1842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1840_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1842_run (by decide +kernel)

def box27686_31_gram1840 : Tree 12 := .split 41 0x60737653637060737653637060737653637060737653b7816370b1977653b78192a06370b19760737653a27121736372b781a0816371537132706175a98397837653607287a175a17081a971a37197317031 3 7 (110109546295297) box27686_31_gram1841 box27686_31_gram1842
private theorem box27686_31_gram1840_checked : box27686_31_gram1840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1838_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1840_run box27686_31_gram1840_left_eq box27686_31_gram1840_right_eq box27686_31_gram1841_checked box27686_31_gram1842_checked

def box27686_31_gram1838 : Tree 12 := .split 20 0xb183918381738073637287a182a1b398983190313270b0a8b193a983b78397839183817387a1a081 1 7 (-41300402572187) box27686_31_gram1839 box27686_31_gram1840
private theorem box27686_31_gram1838_checked : box27686_31_gram1838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1837_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1838_run box27686_31_gram1838_left_eq box27686_31_gram1838_right_eq box27686_31_gram1839_checked box27686_31_gram1840_checked

private def box27686_31_gram1843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1837_right.bind (run row27686Orientation.signs 3 0x847387a13270))).map Grid.toRows)
private def box27686_31_gram1843_run0 : Option (Grid 12) := box27686_31_gram1843_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1843_run0_eq : (box27686_31_gram1837_right.bind (run row27686Orientation.signs 3 0x847387a13270)) = box27686_31_gram1843_run0 := by decide +kernel

private theorem box27686_31_gram1843_run : box27686_31_gram1837_right.bind (run row27686Orientation.signs 3 0x847387a13270) = box27686_31_gram1843_run0 :=
  box27686_31_gram1843_run0_eq

private def box27686_31_gram1843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1843_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram1843_left : Option (Grid 12) := box27686_31_gram1843_leftRows.map Grid.ofRows
private theorem box27686_31_gram1843_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1843_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram1843_left := by decide +kernel

private def box27686_31_gram1843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1843_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram1843_right : Option (Grid 12) := box27686_31_gram1843_rightRows.map Grid.ofRows
private theorem box27686_31_gram1843_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1843_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram1843_right := by decide +kernel

private def box27686_31_gram1844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1843_left.bind (run row27686Orientation.signs 32 0x80b990b88073b072b781b281708187418490b1809840b098b1978173b06287a1b781b281408184712130b198b1976084978391838273817380736472607282a1b78170814081847142a08490b18032709840b7408640b098b19764a56472607287a142a1b781a0817081408184715471a271974198319031849098302130b0a8918390838173a073807387a175a184a1a471a371327187317031))).map Grid.toRows)
private def box27686_31_gram1844_run0 : Option (Grid 12) := box27686_31_gram1844_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1844_run0_eq : (box27686_31_gram1843_left.bind (run row27686Orientation.signs 32 0x80b990b88073b072b781b281708187418490b1809840b098b1978173b06287a1b781b281408184712130b198b1976084978391838273817380736472607282a1b78170814081847142a08490b18032709840b7408640b098b19764a56472607287a142a1b781a0817081408184715471a271974198319031849098302130b0a8918390838173a073807387a175a184a1a471a371327187317031)) = box27686_31_gram1844_run0 := by decide +kernel

private def box27686_31_gram1844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1844_run0.bind (run row27686Orientation.signs 32 0x80b990b88073b072b781b281708187418490b1809840b098b1978173b06287a1b781b281408184712130b198b1976084978391838273817380736472607282a1b78170814081847142a08490b18032709840b7408640b098b197))).map Grid.toRows)
private def box27686_31_gram1844_run32 : Option (Grid 12) := box27686_31_gram1844_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1844_run32_eq : (box27686_31_gram1844_run0.bind (run row27686Orientation.signs 32 0x80b990b88073b072b781b281708187418490b1809840b098b1978173b06287a1b781b281408184712130b198b1976084978391838273817380736472607282a1b78170814081847142a08490b18032709840b7408640b098b197)) = box27686_31_gram1844_run32 := by decide +kernel

private def box27686_31_gram1844_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1844_run32.bind (run row27686Orientation.signs 13 0x80b990b88073b072b781b281708187418490b1809840b098b197))).map Grid.toRows)
private def box27686_31_gram1844_run64 : Option (Grid 12) := box27686_31_gram1844_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1844_run64_eq : (box27686_31_gram1844_run32.bind (run row27686Orientation.signs 13 0x80b990b88073b072b781b281708187418490b1809840b098b197)) = box27686_31_gram1844_run64 := by decide +kernel

private theorem box27686_31_gram1844_run : box27686_31_gram1843_left.bind (run row27686Orientation.signs 77 0x80b990b88073b072b781b281708187418490b1809840b098b1978173b06287a1b781b281408184712130b198b1976084978391838273817380736472607282a1b78170814081847142a08490b18032709840b7408640b098b19764a56472607287a142a1b781a0817081408184715471a271974198319031849098302130b0a8918390838173a073807387a175a184a1a471a371327187317031) = box27686_31_gram1844_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x80b990b88073b072b781b281708187418490b1809840b098b1978173b06287a1b781b281408184712130b198b1976084978391838273817380736472607282a1b78170814081847142a08490b18032709840b7408640b098b19764a56472607287a142a1b781a0817081408184715471a271974198319031849098302130b0a8918390838173a073807387a175a184a1a471a371327187317031 box27686_31_gram1844_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x80b990b88073b072b781b281708187418490b1809840b098b1978173b06287a1b781b281408184712130b198b1976084978391838273817380736472607282a1b78170814081847142a08490b18032709840b7408640b098b197 box27686_31_gram1844_run32_eq (box27686_31_gram1844_run64_eq))

def box27686_31_gram1844 : Tree 12 := .close 77 0x80b990b88073b072b781b281708187418490b1809840b098b1978173b06287a1b781b281408184712130b198b1976084978391838273817380736472607282a1b78170814081847142a08490b18032709840b7408640b098b19764a56472607287a142a1b781a0817081408184715471a271974198319031849098302130b0a8918390838173a073807387a175a184a1a471a371327187317031
private theorem box27686_31_gram1844_checked : box27686_31_gram1844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1843_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1844_run (by decide +kernel)

private def box27686_31_gram1845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1843_right.bind (run row27686Orientation.signs 15 0x9831b0a89183817380737653637287a1a081637153713270617575a17031))).map Grid.toRows)
private def box27686_31_gram1845_run0 : Option (Grid 12) := box27686_31_gram1845_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1845_run0_eq : (box27686_31_gram1843_right.bind (run row27686Orientation.signs 15 0x9831b0a89183817380737653637287a1a081637153713270617575a17031)) = box27686_31_gram1845_run0 := by decide +kernel

private theorem box27686_31_gram1845_run : box27686_31_gram1843_right.bind (run row27686Orientation.signs 15 0x9831b0a89183817380737653637287a1a081637153713270617575a17031) = box27686_31_gram1845_run0 :=
  box27686_31_gram1845_run0_eq

private def box27686_31_gram1845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1845_run0 0 0 3 7 (110109546295297) false).map Grid.toRows)
private def box27686_31_gram1845_left : Option (Grid 12) := box27686_31_gram1845_leftRows.map Grid.ofRows
private theorem box27686_31_gram1845_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1845_run0 0 0 3 7 (110109546295297) false = box27686_31_gram1845_left := by decide +kernel

private def box27686_31_gram1845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1845_run0 0 0 3 7 (110109546295297) true).map Grid.toRows)
private def box27686_31_gram1845_right : Option (Grid 12) := box27686_31_gram1845_rightRows.map Grid.ofRows
private theorem box27686_31_gram1845_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1845_run0 0 0 3 7 (110109546295297) true = box27686_31_gram1845_right := by decide +kernel

private def box27686_31_gram1846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1845_left.bind (run row27686Orientation.signs 32 0x63707632983192a0b781a081a971a2719031b19397839183817321736372763287a1b18063703270b740b098a9838173a0738073765363726072a37153717031))).map Grid.toRows)
private def box27686_31_gram1846_run0 : Option (Grid 12) := box27686_31_gram1846_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1846_run0_eq : (box27686_31_gram1845_left.bind (run row27686Orientation.signs 32 0x63707632983192a0b781a081a971a2719031b19397839183817321736372763287a1b18063703270b740b098a9838173a0738073765363726072a37153717031)) = box27686_31_gram1846_run0 := by decide +kernel

private theorem box27686_31_gram1846_run : box27686_31_gram1845_left.bind (run row27686Orientation.signs 32 0x63707632983192a0b781a081a971a2719031b19397839183817321736372763287a1b18063703270b740b098a9838173a0738073765363726072a37153717031) = box27686_31_gram1846_run0 :=
  box27686_31_gram1846_run0_eq

private def box27686_31_gram1846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1846_run0 0 0 1 10 (69642018960806) false).map Grid.toRows)
private def box27686_31_gram1846_left : Option (Grid 12) := box27686_31_gram1846_leftRows.map Grid.ofRows
private theorem box27686_31_gram1846_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1846_run0 0 0 1 10 (69642018960806) false = box27686_31_gram1846_left := by decide +kernel

private def box27686_31_gram1846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1846_run0 0 0 1 10 (69642018960806) true).map Grid.toRows)
private def box27686_31_gram1846_right : Option (Grid 12) := box27686_31_gram1846_rightRows.map Grid.ofRows
private theorem box27686_31_gram1846_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1846_run0 0 0 1 10 (69642018960806) true = box27686_31_gram1846_right := by decide +kernel

private def box27686_31_gram1847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1846_left.bind (run row27686Orientation.signs 32 0x918398b081738073b062b28160b8b098b19782b6978386738273b792b062763287a1b781b2819831903192a021a0b1806370b098b197978391838273817380736073b792b062763287a182a1b781a081a9716371a2719831903192a021a0b1806370b098b297b1976175a983978391838173a0738073607387a175a1a081a971a371a27121a0))).map Grid.toRows)
private def box27686_31_gram1847_run0 : Option (Grid 12) := box27686_31_gram1847_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1847_run0_eq : (box27686_31_gram1846_left.bind (run row27686Orientation.signs 32 0x918398b081738073b062b28160b8b098b19782b6978386738273b792b062763287a1b781b2819831903192a021a0b1806370b098b197978391838273817380736073b792b062763287a182a1b781a081a9716371a2719831903192a021a0b1806370b098b297b1976175a983978391838173a0738073607387a175a1a081a971a371a27121a0)) = box27686_31_gram1847_run0 := by decide +kernel

private def box27686_31_gram1847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1847_run0.bind (run row27686Orientation.signs 32 0x918398b081738073b062b28160b8b098b19782b6978386738273b792b062763287a1b781b2819831903192a021a0b1806370b098b197978391838273817380736073b792b062))).map Grid.toRows)
private def box27686_31_gram1847_run32 : Option (Grid 12) := box27686_31_gram1847_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1847_run32_eq : (box27686_31_gram1847_run0.bind (run row27686Orientation.signs 32 0x918398b081738073b062b28160b8b098b19782b6978386738273b792b062763287a1b781b2819831903192a021a0b1806370b098b197978391838273817380736073b792b062)) = box27686_31_gram1847_run32 := by decide +kernel

private def box27686_31_gram1847_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1847_run32.bind (run row27686Orientation.signs 3 0x918398b08173))).map Grid.toRows)
private def box27686_31_gram1847_run64 : Option (Grid 12) := box27686_31_gram1847_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1847_run64_eq : (box27686_31_gram1847_run32.bind (run row27686Orientation.signs 3 0x918398b08173)) = box27686_31_gram1847_run64 := by decide +kernel

private theorem box27686_31_gram1847_run : box27686_31_gram1846_left.bind (run row27686Orientation.signs 67 0x918398b081738073b062b28160b8b098b19782b6978386738273b792b062763287a1b781b2819831903192a021a0b1806370b098b197978391838273817380736073b792b062763287a182a1b781a081a9716371a2719831903192a021a0b1806370b098b297b1976175a983978391838173a0738073607387a175a1a081a971a371a27121a0) = box27686_31_gram1847_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x918398b081738073b062b28160b8b098b19782b6978386738273b792b062763287a1b781b2819831903192a021a0b1806370b098b197978391838273817380736073b792b062763287a182a1b781a081a9716371a2719831903192a021a0b1806370b098b297b1976175a983978391838173a0738073607387a175a1a081a971a371a27121a0 box27686_31_gram1847_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x918398b081738073b062b28160b8b098b19782b6978386738273b792b062763287a1b781b2819831903192a021a0b1806370b098b197978391838273817380736073b792b062 box27686_31_gram1847_run32_eq (box27686_31_gram1847_run64_eq))

def box27686_31_gram1847 : Tree 12 := .close 67 0x918398b081738073b062b28160b8b098b19782b6978386738273b792b062763287a1b781b2819831903192a021a0b1806370b098b197978391838273817380736073b792b062763287a182a1b781a081a9716371a2719831903192a021a0b1806370b098b297b1976175a983978391838173a0738073607387a175a1a081a971a371a27121a0
private theorem box27686_31_gram1847_checked : box27686_31_gram1847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1846_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1847_run (by decide +kernel)

private def box27686_31_gram1848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1846_right.bind (run row27686Orientation.signs 9 0x21a061736370607376326175a07375a1a371))).map Grid.toRows)
private def box27686_31_gram1848_run0 : Option (Grid 12) := box27686_31_gram1848_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1848_run0_eq : (box27686_31_gram1846_right.bind (run row27686Orientation.signs 9 0x21a061736370607376326175a07375a1a371)) = box27686_31_gram1848_run0 := by decide +kernel

private theorem box27686_31_gram1848_run : box27686_31_gram1846_right.bind (run row27686Orientation.signs 9 0x21a061736370607376326175a07375a1a371) = box27686_31_gram1848_run0 :=
  box27686_31_gram1848_run0_eq

private def box27686_31_gram1848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1848_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram1848_left : Option (Grid 12) := box27686_31_gram1848_leftRows.map Grid.ofRows
private theorem box27686_31_gram1848_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1848_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram1848_left := by decide +kernel

private def box27686_31_gram1848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1848_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram1848_right : Option (Grid 12) := box27686_31_gram1848_rightRows.map Grid.ofRows
private theorem box27686_31_gram1848_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1848_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram1848_right := by decide +kernel

private def box27686_31_gram1849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1848_left.bind (run row27686Orientation.signs 32 0x409898b696759783867380738471637195414031762121a0637096b843a76175918386738173a07360736072763287a175a184a1a4715471a3716371a271327197317031))).map Grid.toRows)
private def box27686_31_gram1849_run0 : Option (Grid 12) := box27686_31_gram1849_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1849_run0_eq : (box27686_31_gram1848_left.bind (run row27686Orientation.signs 32 0x409898b696759783867380738471637195414031762121a0637096b843a76175918386738173a07360736072763287a175a184a1a4715471a3716371a271327197317031)) = box27686_31_gram1849_run0 := by decide +kernel

private def box27686_31_gram1849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1849_run0.bind (run row27686Orientation.signs 2 0x409898b6))).map Grid.toRows)
private def box27686_31_gram1849_run32 : Option (Grid 12) := box27686_31_gram1849_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1849_run32_eq : (box27686_31_gram1849_run0.bind (run row27686Orientation.signs 2 0x409898b6)) = box27686_31_gram1849_run32 := by decide +kernel

private theorem box27686_31_gram1849_run : box27686_31_gram1848_left.bind (run row27686Orientation.signs 34 0x409898b696759783867380738471637195414031762121a0637096b843a76175918386738173a07360736072763287a175a184a1a4715471a3716371a271327197317031) = box27686_31_gram1849_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x409898b696759783867380738471637195414031762121a0637096b843a76175918386738173a07360736072763287a175a184a1a4715471a3716371a271327197317031 box27686_31_gram1849_run0_eq (box27686_31_gram1849_run32_eq)

def box27686_31_gram1849 : Tree 12 := .close 34 0x409898b696759783867380738471637195414031762121a0637096b843a76175918386738173a07360736072763287a175a184a1a4715471a3716371a271327197317031
private theorem box27686_31_gram1849_checked : box27686_31_gram1849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1848_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1849_run (by decide +kernel)

private def box27686_31_gram1850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1848_right.bind (run row27686Orientation.signs 32 0x97b69675b792b781b28195719731762192a021a096b8b197b17661758673827391439043b792b781a9716371a271762192a082a021a04390b18063703270b098b1976175a9839783a073807391439043607287a175a1a3714371a27170317621))).map Grid.toRows)
private def box27686_31_gram1850_run0 : Option (Grid 12) := box27686_31_gram1850_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1850_run0_eq : (box27686_31_gram1848_right.bind (run row27686Orientation.signs 32 0x97b69675b792b781b28195719731762192a021a096b8b197b17661758673827391439043b792b781a9716371a271762192a082a021a04390b18063703270b098b1976175a9839783a073807391439043607287a175a1a3714371a27170317621)) = box27686_31_gram1850_run0 := by decide +kernel

private def box27686_31_gram1850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1850_run0.bind (run row27686Orientation.signs 16 0x97b69675b792b781b28195719731762192a021a096b8b197b176617586738273))).map Grid.toRows)
private def box27686_31_gram1850_run32 : Option (Grid 12) := box27686_31_gram1850_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1850_run32_eq : (box27686_31_gram1850_run0.bind (run row27686Orientation.signs 16 0x97b69675b792b781b28195719731762192a021a096b8b197b176617586738273)) = box27686_31_gram1850_run32 := by decide +kernel

private theorem box27686_31_gram1850_run : box27686_31_gram1848_right.bind (run row27686Orientation.signs 48 0x97b69675b792b781b28195719731762192a021a096b8b197b17661758673827391439043b792b781a9716371a271762192a082a021a04390b18063703270b098b1976175a9839783a073807391439043607287a175a1a3714371a27170317621) = box27686_31_gram1850_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x97b69675b792b781b28195719731762192a021a096b8b197b17661758673827391439043b792b781a9716371a271762192a082a021a04390b18063703270b098b1976175a9839783a073807391439043607287a175a1a3714371a27170317621 box27686_31_gram1850_run0_eq (box27686_31_gram1850_run32_eq)

def box27686_31_gram1850 : Tree 12 := .close 48 0x97b69675b792b781b28195719731762192a021a096b8b197b17661758673827391439043b792b781a9716371a271762192a082a021a04390b18063703270b098b1976175a9839783a073807391439043607287a175a1a3714371a27170317621
private theorem box27686_31_gram1850_checked : box27686_31_gram1850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1848_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1850_run (by decide +kernel)

def box27686_31_gram1848 : Tree 12 := .split 9 0x21a061736370607376326175a07375a1a371 1 7 (-35863253350089) box27686_31_gram1849 box27686_31_gram1850
private theorem box27686_31_gram1848_checked : box27686_31_gram1848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1846_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1848_run box27686_31_gram1848_left_eq box27686_31_gram1848_right_eq box27686_31_gram1849_checked box27686_31_gram1850_checked

def box27686_31_gram1846 : Tree 12 := .split 32 0x63707632983192a0b781a081a971a2719031b19397839183817321736372763287a1b18063703270b740b098a9838173a0738073765363726072a37153717031 1 10 (69642018960806) box27686_31_gram1847 box27686_31_gram1848
private theorem box27686_31_gram1846_checked : box27686_31_gram1846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1845_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1846_run box27686_31_gram1846_left_eq box27686_31_gram1846_right_eq box27686_31_gram1847_checked box27686_31_gram1848_checked

private def box27686_31_gram1851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1845_right.bind (run row27686Orientation.signs 32 0x918398b0b062b2a1ba8060b8b098b197867380736073b792b0627632b281ba7192a021a06370b19797836073b792763287a182a1b781b281a2719831973192a021a0a980b1806370b098b1979783918382738173807360736372763287a182a1b781a081a971a271983197319031a980b180637032702130b098b197b783978391838173a07380736073765363726072b781a37163715371327187317031))).map Grid.toRows)
private def box27686_31_gram1851_run0 : Option (Grid 12) := box27686_31_gram1851_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1851_run0_eq : (box27686_31_gram1845_right.bind (run row27686Orientation.signs 32 0x918398b0b062b2a1ba8060b8b098b197867380736073b792b0627632b281ba7192a021a06370b19797836073b792763287a182a1b781b281a2719831973192a021a0a980b1806370b098b1979783918382738173807360736372763287a182a1b781a081a971a271983197319031a980b180637032702130b098b197b783978391838173a07380736073765363726072b781a37163715371327187317031)) = box27686_31_gram1851_run0 := by decide +kernel

private def box27686_31_gram1851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1851_run0.bind (run row27686Orientation.signs 32 0x918398b0b062b2a1ba8060b8b098b197867380736073b792b0627632b281ba7192a021a06370b19797836073b792763287a182a1b781b281a2719831973192a021a0a980b1806370b098b1979783918382738173807360736372763287a1))).map Grid.toRows)
private def box27686_31_gram1851_run32 : Option (Grid 12) := box27686_31_gram1851_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1851_run32_eq : (box27686_31_gram1851_run0.bind (run row27686Orientation.signs 32 0x918398b0b062b2a1ba8060b8b098b197867380736073b792b0627632b281ba7192a021a06370b19797836073b792763287a182a1b781b281a2719831973192a021a0a980b1806370b098b1979783918382738173807360736372763287a1)) = box27686_31_gram1851_run32 := by decide +kernel

private def box27686_31_gram1851_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1851_run32.bind (run row27686Orientation.signs 15 0x918398b0b062b2a1ba8060b8b098b197867380736073b792b0627632b281))).map Grid.toRows)
private def box27686_31_gram1851_run64 : Option (Grid 12) := box27686_31_gram1851_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1851_run64_eq : (box27686_31_gram1851_run32.bind (run row27686Orientation.signs 15 0x918398b0b062b2a1ba8060b8b098b197867380736073b792b0627632b281)) = box27686_31_gram1851_run64 := by decide +kernel

private theorem box27686_31_gram1851_run : box27686_31_gram1845_right.bind (run row27686Orientation.signs 79 0x918398b0b062b2a1ba8060b8b098b197867380736073b792b0627632b281ba7192a021a06370b19797836073b792763287a182a1b781b281a2719831973192a021a0a980b1806370b098b1979783918382738173807360736372763287a182a1b781a081a971a271983197319031a980b180637032702130b098b197b783978391838173a07380736073765363726072b781a37163715371327187317031) = box27686_31_gram1851_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x918398b0b062b2a1ba8060b8b098b197867380736073b792b0627632b281ba7192a021a06370b19797836073b792763287a182a1b781b281a2719831973192a021a0a980b1806370b098b1979783918382738173807360736372763287a182a1b781a081a971a271983197319031a980b180637032702130b098b197b783978391838173a07380736073765363726072b781a37163715371327187317031 box27686_31_gram1851_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x918398b0b062b2a1ba8060b8b098b197867380736073b792b0627632b281ba7192a021a06370b19797836073b792763287a182a1b781b281a2719831973192a021a0a980b1806370b098b1979783918382738173807360736372763287a1 box27686_31_gram1851_run32_eq (box27686_31_gram1851_run64_eq))

def box27686_31_gram1851 : Tree 12 := .close 79 0x918398b0b062b2a1ba8060b8b098b197867380736073b792b0627632b281ba7192a021a06370b19797836073b792763287a182a1b781b281a2719831973192a021a0a980b1806370b098b1979783918382738173807360736372763287a182a1b781a081a971a271983197319031a980b180637032702130b098b197b783978391838173a07380736073765363726072b781a37163715371327187317031
private theorem box27686_31_gram1851_checked : box27686_31_gram1851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1845_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1851_run (by decide +kernel)

def box27686_31_gram1845 : Tree 12 := .split 15 0x9831b0a89183817380737653637287a1a081637153713270617575a17031 3 7 (110109546295297) box27686_31_gram1846 box27686_31_gram1851
private theorem box27686_31_gram1845_checked : box27686_31_gram1845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1843_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1845_run box27686_31_gram1845_left_eq box27686_31_gram1845_right_eq box27686_31_gram1846_checked box27686_31_gram1851_checked

def box27686_31_gram1843 : Tree 12 := .split 3 0x847387a13270 1 7 (-41300402572187) box27686_31_gram1844 box27686_31_gram1845
private theorem box27686_31_gram1843_checked : box27686_31_gram1843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1837_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1843_run box27686_31_gram1843_left_eq box27686_31_gram1843_right_eq box27686_31_gram1844_checked box27686_31_gram1845_checked

def box27686_31_gram1837 : Tree 12 := .split 10 0x983092738173807387a1a0739143437132717031 1 10 (64039745413261) box27686_31_gram1838 box27686_31_gram1843
theorem box27686_31_gram1837_checked : box27686_31_gram1837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1807_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1837_run box27686_31_gram1837_left_eq box27686_31_gram1837_right_eq box27686_31_gram1838_checked box27686_31_gram1843_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
