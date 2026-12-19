// Rebinds IPv4 and IPv6 wildcard listeners to loopback; load with DYLD_INSERT_LIBRARIES.
#include <netinet/in.h>
#include <string.h>
#include <sys/socket.h>

static int loopback_bind(int fd, const struct sockaddr *addr, socklen_t len) {
    if (addr && addr->sa_family == AF_INET && len >= sizeof(struct sockaddr_in)) {
        struct sockaddr_in a;
        memcpy(&a, addr, sizeof a);
        if (a.sin_addr.s_addr == htonl(INADDR_ANY)) {
            a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
            return bind(fd, (struct sockaddr *)&a, sizeof a);
        }
    }
    if (addr && addr->sa_family == AF_INET6 && len >= sizeof(struct sockaddr_in6)) {
        struct sockaddr_in6 a;
        memcpy(&a, addr, sizeof a);
        if (IN6_IS_ADDR_UNSPECIFIED(&a.sin6_addr)) {
            a.sin6_addr = in6addr_loopback;
            return bind(fd, (struct sockaddr *)&a, sizeof a);
        }
    }
    return bind(fd, addr, len);
}

__attribute__((used, section("__DATA,__interpose"))) static const void *interpose[] = {
    (const void *)loopback_bind, (const void *)bind};
