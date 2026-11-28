module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0643

private def images : List Nat := [
  0x2481008a644ef4ce2c201423380253e2c3a4800004a83da7490081008a644ef0100243e0d3a8061224d795703004a945af4904033a715a5847c942010cc4c440232517a56693d42010cc4c58022a323bd0230048849af5100f8a4806184a0004883da751000229f03b50203d42010cc4c410508043312f100cc8c92f511f192880408cc045ea20102331f282880408cc14d8401a0e5a45351006839897808c94469598c4009126be2a9008a7c46961a634c5cc0114731002549af8a58a20048849e73204022a717b651408047314792880121d069e337b080408cb12880332698bde022a331a5867c24a201861204c3008a93e29110066492f8284c3008a849e9011528bc676a1338b880508cd1180464e295b846011537c52c1100674d698b1f28a4806184a1180474e295b4c0129b37c524011538bc676a25150804731275008c8cc69718c2011528bda80008a7c46961800231f11a56611006649317a802332332adc8008ce8ccab6a0c2011507cda87c64c2010232c46011937c52b045ec2010232c52618048214f7808a9446961a0022a4f1a5868008c93c695984a200cc9c52f14986011c854264019d158d2c4808c8cc6b71a260119348d6e3464a101cc2252023a331ada692840232293bc0f8cd841214734daa1020e226481008a8bced8204022a4f3b6640091069dea88804549e76a1881008a9c4ef8100243e6d3a8519b4c04288e036703088a43e040091269dea1466e3010a23260121d069d4434944009d0434138b8c22290d90804541e76a05371006441ab14d840191072c1382046231cb34a08101cc228d25100263910145840190e5cc5261006439717808a940ed408515100643993149440190e644537b080440cb1464c2010e32e620115079da8]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25720 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 5, 5, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25721 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25722 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 0, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (15, 0x87c4021f14087c6021ec8087c7021f20087c9001b001084d042130087fd021ff8087ff02200000634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25723 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 5, 0, 0, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (96, 0x3124bc9493d1233e07c9fc1f27f4b8641294a80a529e294a70709402651289944c1c2524b13152b2380a52a1294a7ca529d1a1b089944b2651347094a2651247094b2651589945e1c2588994501c25989493e2338888ce1d23386468636121ce84873f121cf8846821f1d3c7c7501f1d447c74b1f1d307cea91f3aa870e9b1f3a9870e9e1239f448e89123a206861f181790605e51513b0605e618179c544ed1817a0544ee1615245854a1514045854b15140c5854c16153454500121cd0445fd1117f8445ff11180c4460411181444601111808383c40e0f14303b20e0f20383c90c0ed0383ca0c0ed4200d608035c18091080360180930603242895e080364200da06026c180d2),
      (42, 0x121c847c64d1f19387c64f1f198c7c6641f19947c65f1f198111a013e5a5d0de333e5a6105a1f3e5a64e48aa2e26b0f60d9365b88ea958365b90e48a9365b8cd08992c4c5cc88762b237c487291f1b487c6d32e1b307c6ed1f1bb87c6ef1f1ba47c6ea1f27987c9e71f27a07c9e21f278c94aa1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25724 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 5, 0, 0, 5, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25725 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 0, 5, 5, 5, 4, 1] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25726 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 5, 5, 4, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25727 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 0, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25728 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 0, 5, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25729 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 0, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25730 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 0, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25731 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 5, 5, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25732 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25733 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 4, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25734 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 4, 0, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25735 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 5, 5, 5, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25736 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25737 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 0, 5, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25738 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 5, 5, 4, 1] 5 18 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25739 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25740 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (10, 0x4d01e9340744d01bd2c3af4801ed1c0034700151c00e4701c91c086)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25741 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 5, 0, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (6, 0x4f00494404a5101814417e5108353c011)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25742 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 5, 0, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25743 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 2, 0, 0, 5, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (58, 0x7159a5c90c0643f61c56707159bddd0d66d6125e817b642dc19dd49677511e293a7773519d13e674499740bf6451a98f10a63c3fd8712d5e0835740b25b04d1587b2561f11587c5561f19d424a52c5f9c566d723985907867159c9c56716f4b3db56d86a09519070e676791a17cd685f39a17cf6739b19ce6a5d01f9907a563c39d8f0e561c489780605d01f16c11a581b01587c7561f21587c9550fc54b17f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25744 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 0, 5, 0, 5, 5, 5, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (64, 0x97069a5c168992c5e64f459706959c58495115d587fd5620764d7566739ad587fe5620819067891372e44dcf91374644dcd5818d1587ff562001588218e313214312850c459c4a967120e14333850cc95881e8c3b99a82538c3b962c8b461c4856c1198821362084c61c5fa181a483183a0c60d83186a0c6198318620c61783185a0c61583189a14310850c3d9c4995d03020c60863c42d7407d8318258f0e68106718f0e47e0219f800e5d01edf407b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25745 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 5, 0, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25746 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 5, 0, 5, 5, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25747 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 5, 0, 5, 5, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (42, 0x4f06193c1569b0f566c8214f012d3c0409b0e82783f19c09267024a4f06553c0464f00e93c1444f06293c1974f06213c1804f05793c1584f05426c3d29b20793c17f4f053e6c3d49b20826c3d19b20753c1434f06253c15d9b1ffa6c8009b1ffe6c7c99b1f226c7c79b1ff66c7c69b1f166c7c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25748 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 0, 5, 5, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25749 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 5, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25750 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 5, 0, 5, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25751 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 5, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25752 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 5, 0, 5, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25753 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 0, 5, 5, 5, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25754 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 5, 0, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25755 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 5, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25756 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 0, 5, 0, 5, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25757 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 5, 0, 5, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25758 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 0, 5, 5, 5, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25759 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 3, 0, 5, 0, 5, 5, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (60, 0xb42c32d0f38b324e2d0b0b715c4ddd0d8b33a26fd711bc387730dcbcc372ae47ffca671ed0f2cb43cad909fca60246cc97facc6b9dc54cacc6b6c72bbafc686b3166c9cf5f1f2b7c4c81b0f1a8a4004680000a6006a9003aa2c3928002f7236d2cc926c0533acce7dbf5c42f0e22ba5d5ae9755b91ffad9759b43b4ad0ed1b333e2b31a0b1caf6bf1a0acc57aab2bea8ca9eab2bfa8caa280003a6004a90046a2c39a80031)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0643
