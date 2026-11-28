module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1844

private def images : List Nat := [
  0x74d94b80878a902120c024aed541f49c594b80877a9021208034aeb63eb0011023522f62e768d1d6989076a880339020560c22a571214405e8e332710124815eae3416d01208156cc33a6b1214405e4e332917188014aab436f18190205e4c22a8f7d6578100b408cc6188014acb442af7d6568100b408cc128c025a2f626753304024ae953eb005846849a9595f404046951a9595f6825d7a80879b1421580463aa79a57005848a49a779570ba5d5980878b14261880152eb449f1120c0252ed53e33128c025a6f64535019020564c22a2f025d5980878b142120c0252ed549f13304024ae9551f0a8206136ea449e5809c6056ca23269a89c604eca23229009c604e8a232298de8f9100b408cc120c024aad53ef1045f59100b61848120c024acd542af4d633b100d7184a3408014aeb435f4aa5d6980878b1429a5d5b80878b1421408035aad72d3333040252e9545f27c2979100b408cc5098404ed033aa9011c6156f2441ab88984056f233969a0248136ee34165b098404eb0339690098404eb0339698cacfa100b408cc7c657a100b61848bc5f59100b618480118614ed043aab8cdf7a100b61848abe169100b618481208034aeb646af0110235e7172ead0104663aa99aef08be979900b618489c5f7a900b61848abe578900b6184893e978900b618487c6979900b618481010455df389db503e558900b61848200c244eef836abb42557900b618487d6578900b61848ac2577900b61848200c2446ed7526b12080352eb64e2f0110235eb382daf1208034aeb6522f33840242c954aad12880346ed756695088035a6d75531010c245aaf83573008803526d72d31010c245a6d755718a675b900d7184a8184024ae9551ed808c025eaf64d2b12004532c78ceaebd5d3480878b1420184024aa9545ed008c02566f6452b12004532878de6e00888951ebbb4f103e558100b408cc3384024ae9546ad9a637a900d7184a1480683ae55a6ac8a6d3a900d7184a04c8c4da2b19df40588c4d22b19df21280463aa79a6f04c677a100d508ce010c2456f193dab0110235eb174d6d02633a900d7184a010c244eaf85dababe568100b408cc8be979100b408ccaddd3480878b142bc1d5480879b142b4669a900d7184a01048942e76aeae00046849a9595f404669a900d7184a0008c4d22b19df20080463aa79a5701200463ae79d57085dd5480879b1420104684ae95b5f4b55d3480878b14201048a4ae77b57001046742e9aadb2055d3480878b142002299900d7184a8cecfa100b408ccb468f9100b408cc01046742e95d5b29c6cfa100b408cc0468f9100b408cc20048942a76dd6e,
  0x1233b284d71914201d6989478b288339020564c22a379b616a89077a88050984046c833ab34cdd5b80878b142ade299900d7184a4de33a900d7184a01206156ea449ed05c46849a9595f48de69a900d7184a056299900d7184a9c595b80877a902011c614eea441b5011861468a43ad312080352eb645f20110235a6f645751208034aeb651f0121440564e332370120815e6c33975bc592a80877a902120c024aed53e3404592a80877a902]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 7, 5, 2, 0, 2, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (47, 0xb90770bb0d2088baa121c9c14514714514615498b15498a14514514514413cb450a4957120cfb1183341083c80f03720e830e0c51490c51480a49870a49860db76c0c514a0bbd040a498807039f0911300939900897a607039e07039d06802e038abd051aa4051aa3051aa1051aa2051aa0051a95051a94051a930418cc02195303967f02195001012e000c37)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x312a2e3009172f02381618ab268c1f2e05bf16185e20c9f12dcbb82c247a20c9f4294a132c214d20c9f02dcbb72c246e20c9f320c9f2294a122bb2af2bb2ae2bb2b0294a742baa9b294a722c214e294a732baa9c294a7120c6e620c6e720d00420d081294a0d294a0c2a8c6e20d0031db8c0294a0b214396294a0a2801a10703aa0703ab2782481612db1612da1612d91612c61612c51618af1618ac1618ad1618ae268bd1258c0e2400c520cb11233aba20cbfa23211220cb1020cbf920cb0f22d17c22d12722d17d22d12821441b21441a20ce8820ccb21f481a1e474e1db8911db8691c64001c64a31c64a41c63781c63791c64271c64281b0ef31b2d1d1a94951983d31983c31612c71618b21618b01618b1180d891711af16185f161860),
      (33, 0x3607a735ad17358ee81a892a340671331e7b331e6d3014871711f022c5f732459022c6b922d05a22d05922cfcd22cfcc22c98522c9841711f11711b01711b120cb43233ab720cb44314b20294b4f294b5021441f3128a83128613128f6312a5a294b8c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] 3 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x4086fd45066e4487374086fe40870143864f428ab4428ab1428ab3428ab2428ab0428aaf418d47418d49418d48418d4c418d4e418d4d418d4b418d4a3f870a4087023e8c1b3e8c1c3f87093e8c1a3d0c003c805a3b07383a859e39862d38859d37059e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6fc58e2144296e1ea56dbce36cc14167a15267a14967a1bc6b51cc6b51e61f47dc1f47db6ab75469417167a14b53187b5321c2684f2d684f7067986c67a1ab564e8f564cb9564e90564cba6687a365cbd465aa2d564e87542a5b564e8664019e6303c36303d31618b36285ab6111dd1618611618621618641618635fb726603d8d603d015ea73e603d005fb7275ea7285d82385c18b44a87054a87064a8703478c15478c16478c18478c19478c174a87044a87004a87074a86ff5b866b478aad5a805959858b58cb4257a468564b41514b1f5549845549855211e554313e5321e35128605128a75128f55211e6514bd4512a2d50092a4ebd0d4f37914f37904d27dd4f379a4ebd934d27e54c02484b18d14a87084986fc4805be478aae46859c),
      (40, 0x791e685014957807a377ad1d778ef376891775066d53187758c7307191bd564d30684f4d564d31684f4e74a10973246a65cb1f58cb41732468564d2358cd2258cd237211b37211b47011b25fb1485fb1315fb1325fb13e7211b5719e79719e9b7011f258ce865faa5b58ce876e11c520cbcf679866564e4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] 3 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0x8705ad82073982073a8685be85058e8206fc84066b83873882070b7f0c1f7d075e7d075d7d075c7d07597d075a7d075b7f0c1e7d075f7f0c1d7d0acd7d0acc7d0ac97d0acb7d0aca7d0ac87d0ac67d0ac781866d7d0aae7d0aad8000597d0ab97f0c387e858c7d0ab87d0ab57d0ab77d0ab67c059d7c058d7b859d7a8666)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (78, 0x94210955505955505a8e2d1749873976948758ce4a91512791517c90cb4f47875958d0b28fcf4d58cd3054313153215c58d08358d00665a8607211bb58ce8f58ccb98dbe9d1f478e6850a96850a86850a78b83aa5c18b7478c464a873b478ac67d0c467d0c167d0c158a0d488a0d498a0d47938bc492458e91512891517d90cb5047875a57a46a8fcf4e58cd31554fcc554fcd54313253215f56500658d00765a8a75211e458ce9058ccba8e0ee88dbeac8cce2568503e68503d68503c8b83ab4b18d04a873c49873a478ac77d0c177d0c197d0c188a0d4a8a0d4d8a0d4b8a0d4e8a0d4c89073788059d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 7, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 7, 5, 2, 0, 2, 0, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x96d0b19550b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 7, 5, 2, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 7, 5, 2, 0, 2, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 7, 5, 2, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 7, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 5, 2, 0, 2, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1844
