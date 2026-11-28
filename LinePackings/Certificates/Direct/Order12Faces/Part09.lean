module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case15345 : FaceCase 12 Order12.bounds tab12 where
  index := 15345
  code := ⟨"12 bcd,ade,afgh,ahib,bijf,cejg,cfkh,cgld,dKje,eiLf,gIl,hkJ",12,0x610000840010500014041410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x440c24,0x3c5234,0x31443,0x39843,0x2da53,0x35e53,0x855ab9d9c68,0x7de4a652278,0x4a083,0x2a483,0x4d693,0x46693,0x75a8c4,0xadded4,0x95eb04,0xa5a714]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 10], 1⟩,
    .sector ⟨8, [2, 16, 18, 10], 2⟩,
    .sector ⟨8, [2, 16, 18, 10], 3⟩,
    .sector ⟨10, [18, 12, 4, 8], 1⟩,
    .sector ⟨14, [12, 22, 6, 4], 2⟩,
    .sector ⟨16, [6, 21, 18, 8], 2⟩,
    .sector ⟨20, [12, 17, 22], 1⟩,
    .sector ⟨22, [14, 20, 19], 2⟩,
    .fan ⟨12,14,4,10⟩,
    .fan ⟨18,10,8,16⟩]
  tree := .box (.close 7 0x5187517681758765619396736173)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case15383 : FaceCase 12 Order12.bounds tab12 where
  index := 15383
  code := ⟨"12 bcd,ade,afgh,ahib,bijkf,ceg,cflh,cgKd,dLje,eiLk,ejH,gIJ",12,0x284001204010100014041410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x440c24,0x3c5234,0x31443,0x39843,0x2da53,0x35e53,0x85dab4d5c68,0x7d10a65a278,0x4a083,0x52483,0x46693,0x4ea93,0xeacecc5,0x17951ed5,0x4af03,0x5a713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 1⟩,
    .sector ⟨8, [16, 18, 20, 10, 2], 3⟩,
    .sector ⟨8, [20, 10, 2, 16, 18], 1⟩,
    .sector ⟨14, [12, 21, 6, 4], 1⟩,
    .sector ⟨14, [21, 6, 4, 12], 1⟩,
    .sector ⟨20, [8, 18, 15], 2⟩,
    .sector ⟨22, [12, 17, 19], 1⟩,
    .fan ⟨12,14,4,10⟩,
    .fan ⟨18,20,8,16⟩]
  tree := .box (.close 8 0x508750a6a0867085a67586758754a083)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case15393 : FaceCase 12 Order12.bounds tab12 where
  index := 15393
  code := ⟨"12 bcd,ade,afgh,ahib,bijkl,clg,cfJh,cgKd,dje,eiGk,ejHl,ekf",12,0x401401204012100014041410401004145,[0x8ab20406,0x338804,0x8c03,0x1c613,0x69baca16,0x2bce14,0x440c24,0x3c5234,0x31443,0x39843,0x2da53,0x35e53,0x849abbd5c68,0x7d2ca64e278,0x4a083,0x52483,0x5a883,0x46693,0x4ea93,0x56e93,0x7566c4,0x951ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 22], 2⟩,
    .sector ⟨8, [2, 16, 18, 20, 22], 3⟩,
    .sector ⟨12, [4, 10, 19, 14], 2⟩,
    .sector ⟨14, [4, 12, 21, 6], 2⟩,
    .sector ⟨14, [12, 21, 6, 4], 2⟩]
  tree := .box (.close 4 0x6021613021a96173)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case15665 : FaceCase 12 Order12.bounds tab12 where
  index := 15665
  code := ⟨"12 bcd,ade,afgh,ahib,bjkf,ceg,cfklh,cgld,dJK,eLI,eIg,gJh",12,0x214000844020100004041410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x44aedac0c28,0x3c68cb4d238,0x31443,0x39843,0x2da53,0x35e53,0x109d9c65,0xfbca275,0xa46484,0x532884,0xab5694,0x9c2a94,0x3acc3,0x5ded3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨12, [4, 10, 20, 22, 14], 2⟩,
    .sector ⟨12, [20, 22, 14, 4, 10], 2⟩,
    .sector ⟨14, [12, 22, 6, 4], 2⟩]
  tree := .box (.close 5 0x63216130321021a76173)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case15671 : FaceCase 12 Order12.bounds tab12 where
  index := 15671
  code := ⟨"12 bcd,ade,afgh,ahib,bjkf,ceg,cflh,cgJd,dJKL,eHIk,ejIl,gkI",12,0x484001804028100004041410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x449edbc0c28,0x3c6cc74d238,0x31443,0x39843,0x2da53,0x35e53,0x84dc64,0x7ca274,0x52483,0xa65a885,0x15bb5695,0x4ea93,0x56703,0x5eb03,0x4a913,0x52d13]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨8, [2, 18, 20, 10], 3⟩,
    .sector ⟨8, [20, 10, 2, 18], 1⟩,
    .sector ⟨14, [12, 19, 6, 4], 2⟩,
    .sector ⟨18, [15, 17, 20, 8], 2⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 4 0x7561613051a76173)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case15676 : FaceCase 12 Order12.bounds tab12 where
  index := 15676
  code := ⟨"12 bcd,ade,afgh,ahib,bjkf,ceg,cflh,cgKd,dLj,eiLk,ejLH,gIJK",12,0xa84001204010100004041410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x8940c25,0x78cd235,0x31443,0x39843,0x2da53,0x35e53,0x85dab4d5c68,0x7d10a65a278,0x52483,0x4ea93,0x756cc4,0xbd1ed4,0x4af03,0x5a713,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20, 10], 1⟩,
    .sector ⟨8, [2, 18, 20, 10], 3⟩,
    .sector ⟨8, [18, 20, 10, 2], 2⟩,
    .sector ⟨14, [12, 21, 6, 4], 2⟩,
    .sector ⟨20, [18, 23, 15, 8], 2⟩,
    .fan ⟨12,14,4,10⟩]
  tree := .box (.close 4 0x7561613051976173)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case15714 : FaceCase 12 Order12.bounds tab12 where
  index := 15714
  code := ⟨"12 bcd,ade,afgh,ahib,bjkf,cek,clI,cJd,dJG,eHIlk,ejlf,gkj",12,0x504001014028100204001400411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x449e56c0c28,0x3c58474d238,0xcb51445,0xbadda55,0x84dc64,0x7ca274,0x52483,0x2a883,0x55693,0x4ea93,0x8cacc4,0xbce0d4,0x52d23,0x5eb33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨12, [4, 22, 17], 2⟩,
    .sector ⟨18, [8, 15, 17, 22, 20], 2⟩,
    .sector ⟨18, [15, 17, 22, 20, 8], 1⟩,
    .sector ⟨18, [17, 22, 20, 8, 15], 2⟩,
    .fan ⟨20,10,8,18⟩]
  tree := .box (.close 3 0x85a485948572)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case15715 : FaceCase 12 Order12.bounds tab12 where
  index := 15715
  code := ⟨"12 bcd,ade,afgh,ahib,bjkf,cek,clI,cJd,dJLG,eHIlk,ejlf,gkjI",12,0x584001014028100204001400411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x449e56c0c28,0x3c58474d238,0xcb51445,0xbadda55,0x84dc64,0x7ca274,0x52483,0x2a883,0x55693,0x4ea93,0x46cc3,0x5e0d3,0x5e703,0x4ad13,0x52d23,0x5eb33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨8, [18, 20, 10, 2], 2⟩,
    .sector ⟨12, [4, 22, 17], 2⟩,
    .sector ⟨18, [8, 15, 17, 22, 20], 2⟩,
    .sector ⟨18, [15, 17, 22, 20, 8], 1⟩,
    .sector ⟨18, [17, 22, 20, 8, 15], 2⟩]
  tree := .box (.close 3 0x85a485948572)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case15795 : FaceCase 12 Order12.bounds tab12 where
  index := 15795
  code := ⟨"12 bcd,ade,afgh,ahib,bjkf,cekg,cfklh,cgJd,dJL,eHI,elgf,gkI",12,0x484000054028100004041410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x449edbc0c28,0x3c6cc74d238,0x31443,0x39843,0x2da53,0x35e53,0x84dc64,0x7ca274,0x14b46485,0x2a883,0x55693,0x1385ea95,0x328a3,0x55ab3,0x5a8c3,0x56ed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨8, [18, 20, 10, 2], 2⟩,
    .sector ⟨12, [4, 10, 20, 22, 14], 3⟩,
    .sector ⟨12, [10, 20, 22, 14, 4], 2⟩,
    .sector ⟨12, [22, 14, 4, 10, 20], 1⟩,
    .sector ⟨14, [4, 12, 19, 6], 2⟩,
    .sector ⟨16, [19, 23, 6], 1⟩]
  tree := .box (.close 2 0xb972b952)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case15796 : FaceCase 12 Order12.bounds tab12 where
  index := 15796
  code := ⟨"12 bcd,ade,afgh,ahib,bjkf,cekg,cfklh,cgJd,dKL,eLH,eIgf,gIJ",12,0x284000854008100004041410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x112bc0c26,0xf1b4d236,0x31443,0x39843,0x2da53,0x35e53,0x2154cdc66,0x1f2452276,0x2a883,0x55693,0x328a3,0x55ab3,0xb468c4,0x74ecc4,0xbc9ed4,0xac2ed4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨8, [18, 20, 10, 2], 1⟩,
    .sector ⟨8, [18, 20, 10, 2], 2⟩,
    .sector ⟨12, [4, 10, 20, 22, 14], 3⟩,
    .sector ⟨12, [20, 22, 14, 4, 10], 1⟩,
    .sector ⟨12, [20, 22, 14, 4, 10], 2⟩,
    .sector ⟨14, [4, 12, 19, 6], 2⟩,
    .sector ⟨14, [4, 12, 19, 6], 3⟩,
    .sector ⟨14, [12, 19, 6, 4], 2⟩,
    .sector ⟨16, [6, 21, 23], 1⟩,
    .sector ⟨18, [8, 23, 15], 2⟩,
    .sector ⟨22, [17, 19, 12], 1⟩,
    .fan ⟨12,4,10,20⟩,
    .fan ⟨12,14,4,10⟩,
    .fan ⟨20,12,10,8⟩]
  tree := .box (.close 10 0x321032a993a893a721a792a5a975a3747463a9b2)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case15797 : FaceCase 12 Order12.bounds tab12 where
  index := 15797
  code := ⟨"12 bcd,ade,afgh,ahib,bjkf,cekg,cfklh,cgld,dJK,eLI,eIgf,gJh",12,0x214000854020100004041410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x44aedac0c28,0x3c68cb4d238,0x31443,0x39843,0x2da53,0x35e53,0x109d9c65,0xfbca275,0xa46484,0x2a883,0x55693,0x9c2a94,0x328a3,0x55ab3,0x3acc3,0x5ded3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨12, [20, 22, 14, 4, 10], 2⟩,
    .sector ⟨14, [12, 22, 6, 4], 2⟩,
    .fan ⟨12,4,10,20⟩]
  tree := .box (.close 4 0x6021613021a76173)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case16031 : FaceCase 12 Order12.bounds tab12 where
  index := 16031
  code := ⟨"12 bcd,ade,afgh,ahib,bjklf,ceg,cflh,cgJd,dKL,eHk,ejIl,ekIg",12,0x484401804008100004041410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x449edbc0c28,0x3c6cc74d238,0x31443,0x39843,0x2da53,0x35e53,0x10acdc65,0xf952275,0x52483,0x5a883,0x532c84,0xbb5694,0x4ea93,0x56e93,0x5eb03,0x52d13]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20, 22, 10], 1⟩,
    .sector ⟨8, [2, 18, 20, 22, 10], 3⟩,
    .sector ⟨12, [4, 10, 22, 14], 2⟩,
    .sector ⟨12, [22, 14, 4, 10], 1⟩,
    .sector ⟨14, [4, 12, 19, 6], 2⟩,
    .sector ⟨14, [4, 12, 19, 6], 3⟩,
    .sector ⟨14, [19, 6, 4, 12], 1⟩,
    .sector ⟨16, [6, 21, 23], 2⟩,
    .sector ⟨18, [8, 15, 20], 1⟩,
    .fan ⟨20,22,8,18⟩,
    .fan ⟨22,8,20,17⟩]
  tree := .box (.close 7 0x321032b921b7b784b37474b193b1)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
