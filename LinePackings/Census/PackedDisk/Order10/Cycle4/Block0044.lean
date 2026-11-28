module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0044

private def images : List Nat := [
  0x20522194c8b84402906941ae9c54f688a8300023118e54533100ca4424f2b5c4048c2821aa500829310f3c446021449322e0184e2218a8c84604104929ec308107126c4a8403220e934ab000825310f3c404121469322e000462218a7c000120865322e01046521927c08011948649f00105051a4c4b804339829aa2803980340482ac06031c2820aa301c22494c4c44041890629f31200e8124a3b0ce03202920aa102062218a7c9849280e11a0901142648ce4c4c02404c429f3100ca2418e4cc046095243cf1008c4439506cc02410d0639730118a03846824003088e53131000823310e5c5c46400a30913122005488c3bc06111c864172102082194c9b9849b80a3091101046629d34c5c603202920aa00944321d06c80e301902246b128089120c3b8020290683cad20142648ce4c4806384a32251010c2639514cc02228ce441b301882731105cd4202184938f0509006488e3c4061408a7313340a005488c3bc806095243cf1011cc11948940c0111c864172100c4439506cc801198a74d310104c522513bcc08088e5313310144321d06c840410d06397300886429d06c800110c8639702004c522513bc0412986939302004a61a4e4c0061308e52213008864320a7c8403208e5323310088329cc8c8c20388862a501180e2310a94440321c48326a0104c419509b804128c863a7032880145b37a411718536aca90458614dcb2a4126185172ca95458404dc919c44019cc5a63254984045c919cc40090a6be336891288144719c0332641a62a9808a789a8819a254a20491c61100673131928440198a4be70989107814461a02449e0511868095278124619c0122043aa4c32040241f36ac40332247aa487c9840456919c0f610115a46711804531319b84c3009193d2b04dc6145ab2a4136185172ca954d84045c919c4e300938a56d3204024a2f6ade02326259a0812880349317b4c40090c8aa6e31002431ea8cc4e300934c56d32040241f26ae4023222599c86008e9896682044019ca8b2485008c989c6821f3610115a46711006621ea94002332647220a008ce991a882993710115a4679458403d6919c460114e4b2700458403d6919c4c300937c52b,
  0xa443218e5c18a70052320b11024a2198e4c26a645e22a0c0011c2531113cc003388262a2820182339105cc041398a4ccf1202223310e5cc022190a6c1f22004e629333c404131c64c172201c2531113cc04608ce4417300180128c82bc04140ca732481220074ccb2b402410d06397261012509e881806149847aa088094044ccd2be4b80d8e4900670082349105b006139848aa488090074ccb2b4023208e53270009062498a7c08e6400a309132324e028c24444031148649f05100c909e8818402194c44a2e0118e128c8944402190a849ec30044821d26a804031427a20601850229cc920c0111d064d68100c4441526b84604dc86c1441180e821b2511d034d804914292050501847194404a027a1a6909005408c3bd84046665b902700868324b1a48a1498071a087100c99970409c021a6c82c6920940648ce4c5c4032065c9021008e8226d3a9cc980d0120ab610137197040804031c65c102500828490f3b18021a7172c693081073173490c0131d09aca86008674e0b1a4460410a7c98474d903010251040321d3834ab11008839b35980411950649e801802731105900e640c04094400806429f061006230505224e0088e32a08930805498271a08338028311259040440c47324a1200483952698041214c8c9c60118a1390684cc0231c28224a100ce4120a930c0121c48326a011c61310a8cdc600a0c44964009102194c938046380a3091100048311cc8a8402290683a6c0008c309c88288e6281011a492326a03846824023408a7324820192509e8818061289063a4840a125018471942449807120650804621d2898067488262a0801a0e2098a9214201248641e601046629d28a004339828aa486126a0384682404129869ba08038d060124509849380a30911101483120e9b0003388262a08010c2639534c0801198a74a28008c46494f4c404128d0639330000a1010661102040c47326a008c82394c8cc061388862a5080900748cb2b402020c47322a1180e4120a9300c2284e41a131100c51a487c1c6801932246b008ca2418e4ce08149c05998482053701666120a14d00699c42498a038468248c7281011a49038861310a8ccc2022049396c,
  0x8072850419b32022a139066cc04349828a9e8010507292c3cc0a60050320af201823490e5c40671050521b3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1760 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 2, 1, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1761 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 3, 3, 2, 1, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (29, 0x88170084ca3068d3107caa2074e93068c01068aa20647fa0647f905d28602126d05108e04085302126e04085504d0ab04085403823c0340ad02c1290187f80187fc0187fb0212860187f90187fa01417000b18800423c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1762 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 3, 2, 1, 0, 0, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (9, 0x7cd310948540a90ab0a508e098ca309485505d26e05d26d094853)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1763 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 3, 2, 1, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1764 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 3, 2, 1, 0, 0, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (5, 0x647fb0647fc0647f80b81290b00ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1765 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 2, 3, 3, 2, 1, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (27, 0x881540881840881931049071185041100a210490610c8d510c8d41048e10fd73b0fd73c0fd73a0e89730f48850f4883075a090e899a0e00e50d88460d31920cc0bb00423a00423b00423e0c40870c4089)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1766 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 2, 3, 3, 2, 1, 0, 0, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (31, 0x98f3f128c0c1592031591f7159204098ff00f4880149075144aa40a50c40a50c514907c098eaf150ebb098b14128c0d13d37812585d12585b098b8d0f487f149c49144c0313d3771258611318df128c091258620f48610989f2098aab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1767 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 3, 3, 2, 1, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1768 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 2, 3, 3, 2, 1, 0, 0, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (14, 0x1680e71680e81600a41680e91600a510c8d110c8d210c8d317c9aa0f488417013c1680e11680e21600a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1769 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 3, 2, 1, 0, 0, 1, 0] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1770 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 3, 2, 1, 0, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1771 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 2, 1, 0, 0, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1772 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 1, 0, 0, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1773 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1774 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1775 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1776 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (5, 0x1a09cf19c0d519052a188bf61849d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1777 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (4, 0x1c00d51bcbf61b49cf1a89d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1778 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1779 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1780 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (65, 0x33c7c034da083409a033c7c21d4fbe33568d328c3d321b77321b781d4fc21d5b84318bdc316bad30eb6a304bd02f8a7a2f4a6f2eb3332e730e2db3142b5d0c2d64752c936c2b5d352b5d322c5a9e2bcc3c2b5d372a9a9b2a56b829d4a52972ff2082d828e0741eef04283250278be2234bd3278be0278be6276a5126daba262a1f259a482565d724ad0e2423ed239374234bd7234bda22aa50225a3b2189c0211a9f208b332063c41fea1d1d4b441f4bf21ec9ba1e74721d82e51d8b3c1d42f01ccb49)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1781 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (6, 0x33c7d036c947361d6635b2fd33c3a535729e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1782 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (8, 0x394b063942a43942bd38b1d13782a43871d1378b063702bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1783 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1784 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (37, 0x3a89e2452a4c44ab7644594343d4504288b24308ce4288b142294c3a8fd6419b764124ce3b91903a8ea63a8fd740ea543b50d7402ba93fcace3f10e53e42983da38e3eaebe39f24539f3463e429a3a94683da3ce3d69b73cdc5b3c63e53b85cb39f2473b454b3a94693a053039f348)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1785 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (14, 0x305075305c4942888042887f480aa4480c0347ca8a4308c9470a8a45cecd21850f46c8c94631c145c50f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1786 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1787 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 3 1 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (4, 0x49c0a4494b6b49430848b090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1788 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (13, 0x4e1aba4d5a9b4d9d37328c3c4d5a9f4cb2ff4c5b784c5b772bcc3d4b94a54b330e4add664a1b84)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1789 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1790 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (50, 0x5d2bad5cea1f5c4bdc5c4be25c4be65c4be04e8fbe5b96b85b0a6f5b0bf24e8b444baa1d4e8fc24e8b495a87c05a4b335a87c25a4b3c59aa51595a48581a9e539d32539d3558ca7a58c9c0581a3b57ea5057168d56c9a05509ba56733355b472552f0454f31451d36c542475539d0c528bd0532b6a528bd3528bda528bd75263ed51d374516d0e50a5d7501a084fa3c44f20744e82f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1791 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (8, 0x5f09475a83a55a87d05a42d85a42e55eb29e5e72fd5df250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1792 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1793 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (63, 0x44594c63ce146286e06197be6160a944594963ce156286e26c43b96197c06bc3e96160b56a0e176956ff6b194c67182b6b194d6b194e3d92ae6b19496898906b194b6b194a6a0e146ad3596a0e1544594d67d82b6993596519316956fe6898b868703067d82d3da0a964d7be67182d66b0306658b844594a44594b66589065c04965198e3d92bc64d7673da0b53a03e964d7c06472d06316ff63ce176246e06316fe60d9316152ae6287476246e26197676152bc60d98e6003b95f8049)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1794 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (37, 0x73c8b275e94c6d4fd6752ebe61638e74a9b76163ce6d546874029874029a73c8b16d4fd76d54696bc5306b19437351907345cb728ace46c8ce7264ce71db767123e5709c5b6e32456e3247706b766fea4c6f50e56eeba96c90d722aa546e33466e33486d49e26d94506d4ea66c854b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1795 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1796 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 5 22 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (11, 0x77c880769075774aa477c87f769c49774c03769074769079305079769c4d7600a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1797 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 4 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (2, 0x780b6b780308)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1798 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g1799 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 24 [
      (72, 0x832ae57f6c7d82a962821c388173da7f6c8081a4177f6c7e8173dc2b6a8234da05340986809a052b6a862b6a84205de8205a8b2b6aa0205c28328af17ca3bd7b9a427cab8630eae5304b9c2f88c42f4a115674272db2fb2b5ea92b5ea52d64177dd51a2b5ea77dd1f12b5ed92b5ed72d64242bcccb801bfc7fc9dc7f6c7b7c1ea57ed5267e2fde7ddede7b6f647d339a24ac7b24ac8024ac7d79d51f234ba079d1f322aa477129662188a87caf867c2a867baf0b2063bd1fea1a7a6a851f4bb17b534e2db46e7a9ea9791de87a5ea879dee17929e678f0d0)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0044
